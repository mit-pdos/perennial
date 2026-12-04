# `crypto/rand`'s reader: a plan (fix-semantics step 3, 2026-12-01)

Untrusted documentation: the plan the fix-semantics process asks for, approved by Upamanyu
(2026-12-01) with the decisions of sections 4, 5 and 8, which replace the first draft where they
differ. The goal (Upamanyu, 2026-12-01): give `crypto/rand.Reader` a `Read` method in
the model, so that google/uuid v1.3.1 can be translated from its real code (`NewRandomFromReader`:
`io.ReadFull(rander, uuid[:])`, `rander = rand.Reader`), with no `MODEL:` rewrite of `NewRandom`.

## 1. The symptom

*Incomplete.* `Reader`'s value is `interface.mkOk crypto/internal/rand.reader #()`
(`TrustedCode/crypto/rand.lean`, `Reader.init`), a type with no underlying type and no methods in the
model, so `rand.Reader.Read(p)` is stuck, and so are `io.ReadFull(rand.Reader, p)` and
`rand.Read(p)` (untranslated). Minimal witness:

```go
func Fill() [16]byte {
	var b [16]byte
	if _, err := io.ReadFull(rand.Reader, b[:]); err != nil {
		panic(err)
	}
	return b
}
```

Go (go1.26.11, `-tags purego`): returns, `n = 16`, `err = nil`, for every size tried.

## 2. What Go does (go1.26.11 sources)

* `crypto/rand.Reader = rand.Reader` (`crypto/internal/rand`: `var Reader io.Reader = reader{}`,
  `type reader struct{ drbg.DefaultReader }`).
* `reader.Read(b)`: `if boring.Enabled {...}` (the constant `false` without `boringcrypto`; goose
  folds it), then `drbg.Read(b)`; `return len(b), nil`.
* `drbg.Read(b)`: `if testingReader != nil {...}` (set only by `testing/cryptotest` through a
  linkname); `if !fips140.Enabled { sysrand.Read(b); return }`; else the CTR_DRBG.
* `sysrand.Read(b)`: on first use, `time.AfterFunc(time.Minute, warnBlocked)` with `defer t.Stop()`
  (`warnBlocked` is `println(...)`); `if err := read(b); err != nil || testingOnlyFailRead {
  fatal(...) }`.
* `sysrand.read(b)` (linux): `unix.GetRandom` in chunks (vDSO `vgetrandom`, else
  `syscall.Syscall`), retrying on `EINTR`; on `ENOSYS` the `/dev/urandom` fallback through `os`.
* `crypto/rand.Read(b)`: `if rand.IsDefaultReader(Reader)` (a type assertion to
  `drbg.DefaultReader`), `drbg.Read(b)` (boring folded); else `io.ReadFull(Reader, bb)` into a fresh
  buffer and `copy`; on an error `fatal(...)`; `return len(b), nil`.
* `fatal` (`crypto/rand`, `crypto/internal/sysrand`, `crypto/internal/fips140`): `//go:linkname`
  to the runtime's `fatal`, no Go body. Measured: `fatal error: crypto/rand: failed to read random
  data ...: boom`, exit status 2, a deferred function does not run, `recover` returns nothing.
* FIPS 140-3 under `purego`, measured: `GODEBUG=fips140=on`, `only`, `debug`, `only#x` panic at start
  (`crypto/internal/fips140/check.init.0`: "FIPS 140-3 mode is incompatible with the purego build
  tag"); `fips140=bogus` panics in `crypto/internal/fips140.init.0` ("unknown GODEBUG setting");
  unset and `off` run. So in every run of a purego program that gets past initialization,
  `fips140.Enabled` is `false` and the CTR_DRBG branch is unreachable.

## 3. The goose runs on the real source (R2 evidence)

Config copies in a scratch directory, goose built from this branch, `-dir goose -tags purego`:

| unit | result |
|---|---|
| `crypto/rand`: `Read`, `Reader` | translates but for `fatal`: **irreducible** (external function, `go:linkname`) |
| `crypto/rand`: `Int` (inherited trusted entry) | **translates** (over `math/big`'s `Sub`, `BitLen`, `SetBytes`, `Cmp`, `Sign`, `SetUint64`, untranslated) |
| `crypto/internal/rand`: `reader`, `reader.Read`, `Reader`, `IsDefaultReader` | **translates**; `reader`'s method set has the promoted `drbg.defaultReader` |
| `crypto/internal/fips140/drbg`: `Read`, `DefaultReader`, `testingReader`, `drbgInstance`, `drbgPool`, `init.0` | **translates** (the FIPS branch calls `Counter`'s methods and `getEntropy`, left untranslated: stuck, unreachable) |
| `crypto/internal/sysrand`: `Read`, `read`, `warnBlocked`, ... | fails: `fatal` (**irreducible**) and `println` (**missing feature**: "builtin identifier of type func(string)") |
| `crypto/internal/fips140`: `Enabled`, `debug`, `init.0`, `CAST`, `failfipscast`, `Supported` | fails: `fatal` (**irreducible**), `println` (**missing feature**) |
| `crypto/internal/fips140/check`: `init.0` | fails: `println` (**missing feature**) |
| `crypto/internal/fips140deps/godebug`: `Value` | translates, over `internal/godebug`, untranslated by the user's decision (2026-11-23) |
| `internal/syscall/unix.GetRandom` | `vgetrandom` (`go:linkname`) and `syscall.Syscall` of `uintptr(unsafe.Pointer(...))`: **irreducible** (the `prlimit1` case) |
| `sysrand.urandomRead` | over `os.Open`/`File.Read`: `os` is names-only (Case 33), so stuck |

## 4. The plan, as decided (A; Upamanyu, 2026-12-01)

The decisions (they replace the options this section first listed: P0, the `fatal` exit model, the
`sysrand.read` overlay and the premise name):

1. **A: translate the real code** of `crypto/rand.{Read, Reader}`, `crypto/internal/rand`, `drbg` and
   `crypto/internal/fips140`. Its initialization faithfully needs the `fips140` setting unset or
   `off`. Such a condition is a condition on the machines' initial state, written plainly over
   `crypto.fips140.godebugFips140` (`godebugFips140 = "" ∨ godebugFips140 = "off"`), with no
   intermediate definition; a spec that needs it takes that equation as a hypothesis.
2. **The one trusted model of the entropy source is a Go overlay of `sysrand.Read` itself** (not of
   `read`): it fills `b` with arbitrary bytes, then returns or ends the process (`syscall.Exit(2)`,
   which Perennial models as `AngelicExit`). It replaces Go's timer (`warnBlocked`, which only
   prints), the kernel read, and the `fatal` on its failure.
3. **`fatal` gets no model anywhere** (`crypto/rand`, `sysrand`, `fips140`): a call stays stuck. A
   future `fatal` call might signal a bug, so there is no generic exit model for it.
   `crypto/rand.Read`'s `fatal` (`rand.go:64`) is proved unreachable for the default reader;
   `fips140`'s are reached only in FIPS 140-3 mode, which the condition excludes.
4. **No `println` rule** (P0 dropped). With `Read` overlaid, `warnBlocked` is not needed.
5. **`crypto/rand.Int`** stays as it is (a later item, over `math/big`).

What was implemented:

* **Translated** (real Go): `crypto/rand.{Read, Reader}`; `crypto/internal/rand.{reader,
  reader.Read, Reader, IsDefaultReader}`; `drbg.{Read, DefaultReader, testingReader, drbgInstance,
  drbgPool, init.0, SeedSize, maxRequestSize}`; `fips140.{Enabled, debug, init.0}`; `strings.ContainsAny`
  (`IndexAny(s, chars) >= 0`, for `CAST`'s name check).
* **Go model overlays** (rung 4): `sysrand.Read` (decision 2) and `fips140.CAST`: Go's body up to its
  `Enabled` check, the rest (the self-test, `fatal`, `println`) stuck. `CAST` is the smallest form for
  the FIPS-mode printer `cast.go:54,87` with no `println` semantics: `drbg`'s `init` calls it, so it
  cannot be left untranslated (a call would be stuck in every run). Its stuck point is a stub of the
  model, `stuck`, trusted as `internal/gomodel.Stuck`'s model, because the go command lets
  `crypto/internal/fips140` import only `crypto/internal/...` packages (not `internal/gomodel`).
* **`crypto/internal/fips140/check` is not translated** and cut from `drbg`'s imports: the smallest form
  for its printer (`check.go:104`). Its `init` returns at once with `Enabled` false; with `Enabled`
  (FIPS 140-3 mode) Go panics there (`purego`), and the model, which does not run it, is stuck in
  `drbg`'s `init` (`CAST`'s model) instead: both failures for a package that imports `crypto/rand`
  (it is initialized after it). It does not close the older gap of `crypto/fips140`, whose config
  cuts all imports: a package reaching `check` only through it runs on in the model where Go panics
  (adversarial review, 2026-12-01; `docs/KNOWN_LIMITATIONS.md`, "crypto/rand"). Its
  imports' initializers (`hmac`, `sha256`, ... : self-tests through `CAST`, tables) are no-ops or
  package-local with FIPS 140-3 mode off.
* **Trusted** (rung 5): `crypto/internal/fips140deps/godebug.Value.impl`, for `"#fips140"` only
  (`godebugFips140` or `""`, an arbitrary choice: a `#`-pattern that the caller's stack does not
  match gives `""`), stuck for other names; `internal/godebug` stays untranslated (2026-11-23).
* **Skipped variables**: `crypto/internal/rand.cryptocustomrand` (`godebug.New`, an allocation; its
  reader `CustomReader` is not translated) and `fips140.failfipscast` (`godebug.Value` of an
  undocumented name, which cannot panic; its readers, past `CAST`'s and `PCT`'s `Enabled` check, are
  not translated).
* **Removed from the trusted base**: `crypto/rand.Reader.init` and `internalReader.ty`.

Consequence: `crypto/rand`'s initialization now runs `crypto/internal/fips140`'s, so
`crypto.rand.initialize'.spec` (and `crypto/internal/{fips140, fips140/drbg, rand}`'s) take
`godebugFips140 = "" ∨ godebugFips140 = "off"` as a hypothesis. Every top-level theorem over a
program importing `crypto/rand` (swiftpaxos, through uuid) then names it.

## 5. The trusted text, exactly

`Perennial/TrustedCode/crypto/rand.lean`: `Reader.init` and `internalReader.ty` deleted (`Int.impl`
kept).

`goose/model/overlay/crypto/internal/sysrand/rand.go` (`Perennial/Code/crypto/internal/sysrand.toml`:
`[model] dir = "goose/model/overlay/crypto/internal/sysrand"`, `replaces = ["Read"]`):

```go
// MODEL: Read is the operating system's random source. [...] The model writes an arbitrary
// byte to every element of b, then returns or ends the process with status 2 (syscall.Exit,
// which, like fatal, runs no deferred function and cannot be recovered), an arbitrary choice:
// each of Go's outcomes is one of the model's [...]. Not modelled: the bytes' distribution,
// standard error.
func Read(b []byte) {
	for i := range b {
		b[i] = byte(gomodel.ChooseUint64())
	}
	if gomodel.Choose() {
		syscall.Exit(2)
	}
}
```

(Superseded 2026-12-02: the exit branch calls `gomodel.Exit(2)`, the exit primitive of
`internal/gomodel` (branch `gomodel-exit`; its model is `syscall.Exit`'s, `AngelicExit`), so that
the overlay imports no `syscall` and a program may translate a `syscall` of its own beside
`crypto/rand`; between the branches `sysrand-noexit` and `gomodel-exit` it was an empty loop
`for { }`. The current text is in `rand.go`.)

`goose/model/overlay/crypto/internal/fips140/cast.go` (`Perennial/Code/crypto/internal/fips140.toml`:
`[model] replaces = ["CAST"]`, `trusted = ["stuck"]`):

```go
// MODEL: CAST is Go's body up to its Enabled check; the rest [...] is stuck [...].
func CAST(name string, f func() error) {
	if strings.ContainsAny(name, ",#=:") {
		panic("fips: invalid self-test name: " + name)
	}
	if !Enabled {
		return
	}
	stuck()
}

func stuck() {
	select {}
}
```

`Perennial/TrustedCode/crypto/internal/fips140.lean`: `def stuck.impl : val := internal.gomodel.Stuck.impl`.

`Perennial/TrustedCode/crypto/internal/fips140deps/godebug.lean`:

```lean
noncomputable def Value.impl : val :=
  λ: "name",
    if: "name" =⟨go.string⟩ #(go!"#fips140")
    then (if: ArbitraryInt =⟨go.int64⟩ #(W64 0)
          then #crypto.fips140.godebugFips140
          else #(go!""))
    else Panic "not modelled"
```

The `.toml` changes: `crypto/rand.toml` (`translate = ["!*", "Read", "Reader"]`, `trusted = ["Int"]`);
new `crypto/internal/{rand, sysrand, fips140}.toml`, `crypto/internal/fips140/drbg.toml`,
`crypto/internal/fips140deps/godebug.toml`; `strings.toml` gains `ContainsAny`; and
`etc/update-goose-new.py`'s package list. No step rule, no `GoInstruction`.

## 6. How the specs state it (as implemented)

* `crypto.rand.isInitialized`: `globalAddr Reader ↦□ crypto.internal.rand.defaultReader`, where
  `defaultReader := interface.ok defaultReaderOk`, `defaultReaderOk := interface.mk reader.ty
  #(zero_val reader)`: only the package's own reader, a persistent points-to (no verified program
  assigns `Reader`; the model still runs one that does, `Read`'s other branch being translated).
* `crypto.internal.rand.reader.Read.spec`: `{isPkgInit crypto/internal/rand ∗ p ↦* xs}
  r.Read(p) {RET (p.len, nil); ∃ ys, ⌜ys.length = xs.length⌝ ∗ p ↦* ys}`, for every value `r`.
* The law for `io` clients, `crypto.internal.rand.wp_defaultReader_readerOk : isPkgInit
  crypto/internal/rand ⊢ io.readerOk defaultReaderOk (fun _ _ => True) (fun _ => emp)
  (fun _ _ => False)` (`Results.lean`, over `reader.Read`'s spec). With `E = False`,
  `io.ReadFull.spec`'s `readFullRes` gives `n = len(p)` and `err = nil`.
* `crypto.rand.Read.spec`: `{isPkgInit crypto/rand ∗ b ↦* xs} Read(b) {RET (b.len, nil); ∃ ys,
  ⌜ys.length = xs.length⌝ ∗ b ↦* ys}`: its `fatal` branch is unreachable, as the default reader's
  branch sets no error.
* Internal: `drbg.Read` (no testing reader, `Enabled` false), `sysrand.Read` (over
  `gomodel.Choose`, `ChooseUint64` and `syscall.Exit`), `fips140.CAST` (a name with none of `,#=:`
  and `Enabled` false: returns), `strings.ContainsAny`, `IsDefaultReader` (true for the default
  reader), `fips140deps/godebug.Value` (for `"#fips140"`), and the initializers' specs
  (`crypto/internal/{fips140, fips140/drbg, rand}`'s and `crypto/rand`'s take
  `godebugFips140 = "" ∨ godebugFips140 = "off"`; `isPkgInit` of `fips140` holds `Enabled ↦□ false`,
  `drbg`'s `testingReader ↦□ nil`, `crypto/internal/rand`'s `Reader ↦□ defaultReader`).
* `crypto.rand.Int.spec` is unchanged.

## 7. Tests and evidence (as implemented)

* Semantics witness (`Semantics-Witness:`): the goose example `goose/testdata/examples/cryptorand`
  (`Fill`: `io.ReadFull(rand.Reader, b)` of a 16-byte slice; `Read`: `rand.Read` of one), translated,
  with its proofs in `Perennial/Proof/github_com/mit_pdos/perennial/goose/testdata/examples/cryptorand/`
  (both verified panic-free, under the `fips140` condition for the initialization).
  `Real-use: etcd-grove:github.com/google/uuid.NewRandomFromReader` (v1.3.1, translated in step 3).
* Go evidence, `goose/model/cryptorand/cryptorand_test.go`, passing on go1.26.11 and go1.27.3
  (linux/amd64): `TestReadFillsAll` (`rand.Read`, `rand.Reader.Read` and `io.ReadFull(rand.Reader)`
  return `len(p), nil` for sizes 0, 1, 16, 4096, 1<<20); `TestFatalEndsProgram` (a replaced failing
  `Reader`: `fatal error:`, status 2, no deferred function, no `recover`: the runtime's `fatal`,
  which `sysrand.fatal` is too, behaves as the overlay's `syscall.Exit(2)`); `TestFips140PuregoStart`
  (built `-tags purego`: runs for unset and `off`, panics before `main` for `on`, `only`, `debug`
  and an unknown value). The overlay's coverage is structural (every byte string, either outcome).
* `docs/KNOWN_LIMITATIONS.md`: "Program exit" says `sysrand.Read`'s model exits; a new "crypto/rand"
  section. README: "Platform" (no BoringCrypto build), "Environment premise (GODEBUG `fips140`)"
  (the condition, `fips140`'s `init` now run) and the trusted-initializer list (`crypto/rand.Reader`
  translated).

## 8. Decisions (were the open questions)

* **Q1.** A, with the condition `godebugFips140 = "" ∨ godebugFips140 = "off"` on the initial state,
  stated plainly (no `GodebugFips140Off` in new specs; the existing definition is left for
  `crypto/sha1`'s specs).
* **Q2.** Neither: the overlay is of `sysrand.Read` (decision 2), with no premise.
* **Q3.** No P0 and no trusted `warnBlocked`: `Read`'s overlay replaces it; `CAST` is overlaid up to its
  `Enabled` check and `check` is not translated (section 4).
* **Q4.** `crypto/rand.Int` stays as it is.
* **Q5.** No `AngelicExit` for `fatal`: it stays stuck; only `sysrand.Read`'s model exits.
* Side note, outside this plan: `Golang/Defn/Predeclared.lean` has `def complex : GoString :=
  go!"close"`, which looks like a typo; nothing names `go.complex` today.

## 9. Step 3 (etcd-grove, after this lands; coordinated with zeldovich-proving-3)

Translate the real google/uuid v1.3.1. Drop the `module_models` entry
`"github.com/google/uuid": "models/uuid"` in `etc/dsv/swiftpaxos.py` and delete `models/uuid/`, its
`tpdifftest` cases and `models/README.md`'s row. The toml translates `New`, `NewRandom`,
`NewRandomFromReader`, `Must`, `UUID.ID`, `xvalues`, `rander`, `poolEnabled`, `poolMu`, `poolPos`,
`pool` (with `newRandomFromPool`, unreachable while `poolEnabled ↦□ false`). The other package
variables are translated if they are zero values or function values, or `[[skip]]`ped:
`NameSpace* = Must(Parse(const))`, whose initializers terminate without a panic and have no
translated reader. Prove:

* `NewRandom` over `io.ReadFull.spec` and `wp_defaultReader_readerOk` (`rander ↦□ defaultReader`, from uuid's
  `isPkgInit`);
* `New` over `Must`;
* `UUID.ID` (`binary.BigEndian.Uint32(uuid[0:4])`).

That retires `New`'s and `UUID.ID`'s axioms. Then bump the Perennial pin, and thread the condition
`godebugFips140 = "" ∨ godebugFips140 = "off"` (Q1) into the swiftpaxos statement. `NewRandom`'s
proof uses `crypto.internal.rand.wp_defaultReader_readerOk` (section 6).
