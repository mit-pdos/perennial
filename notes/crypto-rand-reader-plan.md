# `crypto/rand`'s reader: a plan (fix-semantics step 3, 2026-12-01)

Untrusted documentation: the plan the fix-semantics process asks for. Nothing trusted changes before
the user approves it. The goal (Upamanyu, 2026-12-01): give `crypto/rand.Reader` a `Read` method in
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

## 4. The plan (recommended: A)

### P0, a prerequisite item of its own: `print`/`println`

goose refuses `println`, which `sysrand.warnBlocked`, `fips140.CAST` and `check.init.0` call. The
fix is rung 3: goose emits `FuncResolve go.println [t₁, …, tₖ]` like every builtin, and one rule
makes the call evaluate to `#()` (standard error is not modelled, as for the standard streams in
Case 33; Go's `println` cannot panic; a write that blocks is a prefix of the model's run). One goose
branch, one rule, a semantics test. **Risk:** a rule at every arity made the semantics inconsistent
for `min`/`max` (#718), so P0 gets its own fix-semantics plan, designed around that, before A's
implementation. If the user prefers not to extend the semantics now: trust `sysrand.warnBlocked` as
a no-op (rung 5; R2 grades it REWORK, so it would need the user's decision, as `crypto/sha1`'s
`init.0` had), and leave `CAST`/`check.init.0` as in B below.

### A: translate down to the irreducible

Translated (real Go, rung 2): `crypto/rand.{Read, Reader}`; `crypto/internal/rand.{reader,
reader.Read, Reader, IsDefaultReader}`; `drbg.{Read, DefaultReader, testingReader, drbgInstance,
drbgPool, init.0}`; `sysrand.{Read, warnBlocked, firstUse, testingOnlyFailRead}`;
`fips140.{Enabled, debug, init.0, CAST, failfipscast, Supported}`; `check.{init.0, Verified, Linkinfo,
zeroSum}`; `fips140deps/godebug` names-only. Each package's `imports` cut to what its translated
bodies call (each cut initializer checked unobservable when implementing). `crypto/internal/rand`'s
`cryptocustomrand = godebug.New("cryptocustomrand")` is a `[[skip]]` (reason: `New` is `return
&Setting{name: name}`, an allocation; its one reader, `CustomReader`, is untranslated).

Trusted (the whole new trusted text, section 5):

1. `fatal.impl` in `crypto/rand`, `crypto/internal/sysrand`, `crypto/internal/fips140`:
   `AngelicExit`, as `syscall.Exit`.
2. The Go model overlay of `sysrand.read` (rung 4).
3. `crypto/internal/fips140deps/godebug.Value.impl` (rung 5), in place of `internal/godebug`.

Removed from the trusted base: `crypto/rand.Reader.init` and `internalReader.ty` (now translated).
Kept: `crypto/rand.Int` (inherited, translates: section 8, Q4).

Why each rung:

* `fatal` has no Go body. **Exit, not stuck.** Go ends the process (status 2, no deferred function,
  no `recover`): the model's `AngelicExit` has that behaviour, so nothing is assumed. A stuck model
  would make every caller unprovable, since the overlay's error is an arbitrary choice. A fatal error
  then ends a run the theorems count as safe, as `os.Exit` does (README, "Program exit"): it is
  reached only on a kernel RNG failure, a `testingReader`, or a replaced `Reader` that returns an
  error (Go crashes there too). The user framed it as "a fault model can treat [it] as not covered":
  with the exit, the spec the user prefers (`Read` fills `p`, returns `len(p), nil`) is provable,
  because `wp_AngelicExit` proves every postcondition, and no assumption enters the model.
* **`sysrand.read`, not `unix.GetRandom`.** R2's innermost irreducible unit is `GetRandom` (the
  `prlimit1` shape). But a faithful `GetRandom` model returns `ENOSYS` too (a pre-3.17 kernel, a
  seccomp filter), and then `read` takes the `/dev/urandom` fallback through `os`, which is stuck:
  `Read` could not be proved. Excluding `ENOSYS` would be a reachable assumption (R3). `read` is the
  lowest unit whose model gives a provable `Read` with no assumption: it is the platform's entropy
  source, and both of its paths end in system calls. (Alternative A′: overlay `GetRandom`, plus an
  opaque environment premise "getrandom is available", like `GodebugFips140Off`. It has less
  trusted Go but one more premise in every top-level theorem: Q2.)
* `godebug.Value`: `internal/godebug` stays untranslated, by the 2026-11-23 decision. The model of
  the one function its translated callers reach is smaller than trusting `fips140.init.0` whole (the
  `crypto/fips140.enabled.init` precedent): the switch, and its panic on an unknown value, stay
  translated Go.

Consequence (faithful, and the main thing to decide, Q1): `crypto/rand`'s initialization now runs
`crypto/internal/fips140`'s and `check`'s initializers. Like Go's, they panic unless the setting is
unset or `off`, so `crypto.rand.initialize'.spec` takes `GodebugFips140Off` as a premise. Today the
model does not run them, and the README documents the gap: without the premise, a theorem claims "no
panic" for purego runs with `fips140=on`, which panic at start. Every top-level theorem over a
program importing `crypto/rand` (swiftpaxos, through uuid) then names `GodebugFips140Off`.

### B (fallback): one overlay at `drbg.Read`

Translate `crypto/rand.{Read, Reader}` and `crypto/internal/rand`. Write a Go model overlay of
`drbg.Read` (write arbitrary bytes to `b`, or `fatal`), and keep `fips140`, `sysrand` and `check`
out of the imports, as today. The trusted base is then one five-line overlay and `crypto/rand.fatal`,
with no new semantics and no new premise. It keeps today's FIPS-mode gap, and R2 grades the overlay
REWORK (`drbg.Read` translates), so landing it needs the user's explicit decision, recorded as
`crypto/sha1`'s `init.0` was.

## 5. The trusted text, exactly (A)

`Perennial/TrustedCode/crypto/rand.lean` (and the same definition in new files
`TrustedCode/crypto/internal/sysrand.lean`, `TrustedCode/crypto/internal/fips140.lean`, with "the
package" for `crypto/rand`); `Reader.init` and `internalReader.ty` deleted:

```lean
/-- `fatal(s string)` (`//go:linkname fatal`, no Go body; the runtime's `fatal`): the process ends
with status 2 after writing `fatal error: ` and `s` to standard error; no deferred function runs
and `recover` cannot stop it. The model: `AngelicExit`, as `syscall.Exit.impl`; the message is not
modelled. -/
def fatal.impl : val :=
  λ: "s",
    AngelicExit #()
```

`goose/model/overlay/crypto/internal/sysrand/read.go` (`Perennial/Code/crypto/internal/sysrand.toml`:
`[model] dir = "goose/model/overlay/crypto/internal/sysrand"`, `replaces = ["read"]`):

```go
// The Go model of crypto/internal/sysrand.read (Perennial/Code/crypto/internal/sysrand.toml,
// [model]), spliced into rand_getrandom.go (linux, the platform Perennial translates) in place
// of the real declaration.

package sysrand

import (
	"errors"
	"internal/gomodel"
)

// MODEL: read is the operating system's random source. Go's body calls the getrandom system
// call (unix.GetRandom: the vDSO's vgetrandom, else syscall.Syscall) on chunks of b, retrying
// on EINTR, and on ENOSYS reads /dev/urandom through os; neither system call, nor os's files,
// has semantics. Go's read writes some of b's bytes (all of them when it returns nil), returns
// nil or a non-nil error, or blocks; it cannot panic. The model writes an arbitrary byte to
// every element of b, then returns nil or errors.New of an arbitrary string, an arbitrary
// choice: each of Go's outcomes is one of the model's (an element Go leaves unwritten holds
// its old value, one of the model's bytes; read's one caller, Read, uses an error only through
// err != nil and err.Error()), and a read that blocks is a prefix of the model's run. The
// bytes' distribution is not modelled.
func read(b []byte) error {
	for i := range b {
		b[i] = byte(gomodel.ChooseUint64())
	}
	if gomodel.Choose() {
		return errors.New(gomodel.ChooseString())
	}
	return nil
}
```

`Perennial/TrustedCode/crypto/internal/fips140deps/godebug.lean`:

```lean
/-- `Value(name string) string` (`return godebug.New(name).Value()`, over `internal/godebug`,
not translated: see `crypto.fips140.godebugFips140`): the text of the run's GODEBUG setting
`name` (a leading `#`: an undocumented setting, kept out of the metrics). For `"#fips140"` the
model returns `crypto.fips140.godebugFips140`, the text, as Go does; for `"#failfipscast"` an
arbitrary string (`arbitraryString`), which covers every setting; for any other name it is
stuck, where Go returns the setting or, for a name `internal/godebugs` does not list, panics (no
translated caller passes another name). Go's `Value` cannot panic on these two names. -/
noncomputable def Value.impl : val :=
  λ: "name",
    if: "name" =⟨go.string⟩ #(go!"#fips140") then #(crypto.fips140.godebugFips140)
    else if: "name" =⟨go.string⟩ #(go!"#failfipscast") then App (Val arbitraryString) (Val #())
    else Panic "not modelled"
```

The `.toml` changes: `crypto/rand.toml` `translate = ["!*", "Read", "Reader"]`, `trusted = ["Int",
"fatal"]`; new `crypto/internal/{rand, sysrand, fips140}.toml`, `crypto/internal/fips140/{drbg,
check}.toml`, `crypto/internal/fips140deps/godebug.toml` (the lists of section 4), and
`etc/update-goose-new.py`'s package list. No step rule and no `GoInstruction` (P0 is separate).

## 6. How the specs state it

* `crypto.rand.isInitialized` names the reader: `globalAddr Reader ↦□ crypto.rand.defaultReader`,
  where `defaultReader := interface.mkOk crypto.internal.rand.reader.ty #(zero reader)`. This is
  the user's "only the package's own reader", as `wp_Int`: a persistent points-to, so no verified
  program assigns `Reader`, while the model still runs one that does (`Read`'s other branch is
  translated).
* `crypto.internal.rand.reader.Read.spec`: `{isPkgInit crypto/internal/rand ∗ p ↦* xs}
  r.Read(p) {RET (len xs, nil); ∃ ys, ⌜ys.length = xs.length⌝ ∗ p ↦* ys}`, for every value `r`.
* A proved law for `io` clients, `crypto.rand.Reader_readerOk : isPkgInit crypto/rand ⊢
  io.readerOk defaultReaderOk (fun _ _ => True) (fun _ => emp) (fun _ _ => False)`. With
  `E = False`, `io.ReadFull.spec`'s `readFullRes` gives `n = len(p)` and `err = nil`.
* `crypto.rand.Read.spec`: `{isPkgInit crypto/rand ∗ p ↦* xs} Read(p) {RET (len xs, nil); ∃ ys,
  ⌜ys.length = xs.length⌝ ∗ p ↦* ys}`.
* Internal: `drbg.Read`, `sysrand.Read` (over time's `AfterFunc`/`Timer.Stop` specs and the
  overlay's), `fips140.CAST` (`Enabled` false: returns), `IsDefaultReader` (true for the default
  reader), `fatal.spec` (postcondition `False`, as `syscall.Exit.spec`), and the initializers' specs
  (`fips140`'s and `check`'s with `⌜GodebugFips140Off⌝`; `isPkgInit` of `fips140` holds
  `Enabled ↦□ false`, `drbg`'s `testingReader ↦□ nil`).
* `crypto.rand.Int.spec` is unchanged.

## 7. Tests and evidence

* Semantics witness (`Semantics-Witness:`): a goose example `goose/testdata/examples/cryptorand`
  (`Fill` above, and `rand.Read` of a 16-byte slice), translated, with its proof in
  `Perennial/Proof/.../cryptorand/` (each function verified panic-free).
  `Real-use: etcd-grove:github.com/google/uuid.NewRandomFromReader` (v1.3.1, translated in step 3).
* Go evidence, `goose/model/cryptorand/` (tests beside the models, as `goose/model/runtime/exit_test.go`):
  `TestReadFillsAll` (`rand.Read` and `rand.Reader.Read` return `len(p), nil` for sizes 0, 1, 16,
  4096, 1<<20; Go's documentation, `rand.go`: "It never returns an error, and always fills b
  entirely"); `TestFatalEndsProgram` (a subprocess with a replaced failing `Reader`: `fatal error:`,
  status 2, no deferred function, no `recover`: the claim of `fatal.impl`);
  `TestFips140PuregoPanicsAtStart` (a subprocess built `-tags purego` under each `fips140` setting:
  panics at start but for unset and `off`: the claim behind translating `fips140.init.0`/`check.init.0`
  and `GodebugFips140Off`). The overlay's coverage is structural (every byte string, either outcome).
* `docs/KNOWN_LIMITATIONS.md`: "Program exit" gains the fatal errors modelled as an exit; a new
  "crypto/rand" entry: the distribution and uniqueness are not modelled; the `/dev/urandom` fallback
  and the kernel's errors are covered only as "some error, then exit"; a replaced `Reader` is
  modelled but outside the specs; builds with `GOEXPERIMENT=boringcrypto` are not covered (goose
  translates the build without it). README "Platform" says the last (beside `purego`), and
  "Environment premise (GODEBUG fips140)" is updated: the initializers now run.

## 8. Open questions

* **Q1 (main).** In A, `GodebugFips140Off` becomes a premise of `crypto/rand`'s initialization, so of
  swiftpaxos's top-level theorem through uuid. This is faithful (Go panics at start otherwise), and
  it closes today's documented gap for `crypto/rand`. Accept it, or choose B, which keeps the gap and
  needs no premise?
* **Q2.** The `sysrand.read` overlay (no premise), or A′: `unix.GetRandom` overlaid as R2's innermost
  unit, plus an opaque environment premise that getrandom is available?
* **Q3.** P0 (`println` in goose and the semantics) as its own preceding branch, or a trusted no-op
  `warnBlocked` by the user's decision?
* **Q4.** `crypto/rand.Int` is an inherited trusted entry that goose translates (over untranslated
  `math/big` methods). Leave it for a separate item, as proposed?
* **Q5.** Is the AngelicExit reading of `fatal` (a fatal error ends a run counted safe) the intended
  "not covered"?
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

* `NewRandom` over `io.ReadFull.spec` and `Reader_readerOk` (`rander ↦□ defaultReader`, from uuid's
  `isPkgInit`);
* `New` over `Must`;
* `UUID.ID` (`binary.BigEndian.Uint32(uuid[0:4])`).

That retires `New`'s and `UUID.ID`'s axioms. Then bump the Perennial pin, and thread
`GodebugFips140Off` (Q1) into the swiftpaxos statement.
