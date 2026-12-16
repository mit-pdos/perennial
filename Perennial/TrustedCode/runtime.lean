/-
Trusted code for `runtime`: `Gosched.impl`, the stack walk behind `Callers` (`callers.impl`), the linker-set
`buildVersion` (`buildVersion.init`) and the package's `init` functions (`init.«k».impl`, opaque), in namespace
`runtime`, as the generated package.
-/
module

public import Perennial.Golang.Defn.Pre

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace runtime

/-- **The binary's `runtime.buildVersion`**: the string the linker wrote into it (see
`buildVersion.init`), fixed for the whole run. The model knows nothing of it: it is opaque, nothing
is proved about it, and a theorem about a program holds whatever string it is. A theorem that
needs a property of it takes the property as a premise, as `crypto.fips140.GodebugFips140Off` is
for the `fips140` setting (for example that it is valid UTF-8: a standard `go build` writes the
toolchain's version, `go1.27.3` or `devel ...`, and only `-ldflags -X runtime.buildVersion=<s>`
writes an arbitrary string). -/
opaque buildVersionValue : GoString

section code
variable [GooseExts] [GoGlobalContext]

/-- `Gosched()` (`proc.go`): yields the processor (`checkTimeouts()`, empty on linux, then
`mcall(gosched_m)`: assembly and the scheduler, which the semantics does not model). The model
returns: a yield after which the same goroutine runs on is a schedule Go also has, and the
semantics' interleaving gives every other one; neither can panic. Trusted rather than a Go model
in the overlay: an overlay replacement would also be what the runtime's own callers run in gc
builds, and `runtime.GC` loops on `Gosched` while it waits for the sweep. -/
def Gosched.impl : val :=
  λ: <>,
    #()

/-- The initialization of `buildVersion` (`runtime/extern.go`), the string `Version` returns:

```go
// buildVersion is the Go tree's version string at build time.
// ...
// This is set by the linker.
var buildVersion string
```

The Go declaration has no initializer: the linker writes the value into the binary's data
(`cmd/link/internal/ld/main.go`: `addstrdata1(ctxt, "runtime.buildVersion="+buildVersion)`, with
`buildVersion` the toolchain's `buildcfg.Version`, the first line of `$GOROOT/VERSION` for a
release, plus `-X:<experiments>` when `GOEXPERIMENT` differs from the default), and `schedinit`
replaces an empty value by `"unknown"` before any package is initialized (`proc.go`). The linker's
`-X runtime.buildVersion=<s>` sets it to any string `s`, invalid UTF-8 included (Go evidence:
`goose/model/runtime/version_test.go`). Nothing writes it after that: `runtime` itself does not,
and a `//go:linkname` pull of it from another package is refused by the default linker (since Go
1.23; only `-ldflags=-checklinkname=0` allows it, and goose does not model `go:linkname`).

The model allocates the variable and stores `buildVersionValue`, the opaque string standing for
the linker's value: every value Go can have is one it may be, as nothing is known of it. It
cannot panic, nor can Go's (the value is in the binary). Goose runs it where it would allocate
a translated variable (before the imported packages' initializers), as for every trusted variable
without an initializer.

Why trusted: goose translates the declaration (a variable without an initializer is allocated
with its zero value), but that model would be unfaithful: `Version` would return `""`, where Go
returns the linker's string. The linker's write is not Go code. `Version` itself is translated. -/
noncomputable def buildVersion.init : val :=
  λ: <>,
    go.GlobalAlloc go!"runtime.buildVersion" go.string #() ;;
    GlobalVarAddr go!"runtime.buildVersion" #() <-[go.string] #buildVersionValue

/-- `callers(skip int, pcbuf []uintptr) int` (`traceback.go`), which `Callers` calls: Go walks the
calling goroutine's stack (`getg`, `sys.GetCallerPC`/`GetCallerSP`: compiler intrinsics with no
Go body, and the unwinder over the binary's tables) and writes return program counters into a
prefix of `pcbuf`. The model is a call of `callersModel`, translated Go that the overlay adds
(`goose/model/overlay/runtime/traceback.go`, whose MODEL: comment says why it has every behaviour
of Go's): it writes a prefix of `pcbuf` with arbitrary words and returns its length, at most `2^40 - 1`: **a stack has
fewer than `2^39` frames** (`README.md`, "Model assumption (stack depth)", which gives the
bound's derivation from `maxstackceiling` and the inliner's budget), so a caller that grows its
buffer until it is not filled (zap's `stacktrace.Capture`) stops. `callers`
is not replaced by the model, so that gc builds run the real stack walk. -/
noncomputable def callers.impl : val :=
  λ: "skip" "pcbuf", FuncResolve go!"runtime.callersModel" [] #() "skip" "pcbuf"

/-! ### The package's `init` functions

`runtime`'s nine `func init()`s, `init.«0»` to `init.«8»` (gc's names, in file order), are runtime
internals, not translated. Each is modelled by an **`opaque` body, not a model**: nothing here says what
it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it
takes no `GoLocalContext` and no `GoSemanticsFunctions`), to which the generated `Assumptions` pin the
function table (`init.«k»_unfold : FuncUnfold init.«k» [] init.«k».impl`). Perennial claims nothing of
these bodies: a client that runs `runtime`'s initializer states as its own trust-boundary assumption that
they return (reading each constant as `λ: <>, #()` is a model of that assumption). Pinned this way, no
instance can bind `init.«k»` to another body. -/

/-- `runtime`'s `init` of `arena.go` (gc's `init.0`): checks the user-arena chunk size against the
page and heap-arena sizes (`throw` on a mismatch) and initializes `userArenaState.lock`. Opaque (see
above). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `cpuflags_amd64.go` (gc's `init.1`): sets `memmoveBits` from the CPU's
features (`cpu.X86.HasAVX`, `HasERMS`, `HasFSRM`). Opaque (see above). -/
opaque init.«1».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `mgcstack.go` (gc's `init.2`): checks `stackWorkBuf` and `stackObjectBuf`
fit in a `workbuf` (`panic` otherwise). Opaque (see above). -/
opaque init.«2».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `mgcwork.go` (gc's `init.3`): checks `workbufAlloc` is a multiple of the
page and workbuf sizes (`throw` otherwise). Opaque (see above). -/
opaque init.«3».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `mstats.go` (gc's `init.4`): checks the alignment of `memstats.heapStats`
and the size of `heapStatsDelta` (`throw` otherwise). Opaque (see above). -/
opaque init.«4».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `preempt.go` (gc's `init.5`): computes `asyncPreemptStack` from the stack
frames of `asyncPreempt`, `asyncPreempt2` and `xRegRestore` (`throw` if above `stackNosplit`).
Opaque (see above). -/
opaque init.«5».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `proc.go` (gc's `init.6`): sets `internal/runtime/exithook`'s `Gosched`,
`Goid` and `Throw`. Opaque (see above). -/
opaque init.«6».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `proc.go` (gc's `init.7`): starts the forcegc helper goroutine (`go
forcegchelper()`). Opaque (see above). -/
opaque init.«7».impl [GooseExts] [GoGlobalContext] : val

/-- `runtime`'s `init` of `signal_unix.go` (gc's `init.8`): checks `len(sigtable) == _NSIG` (`throw`
otherwise). Opaque (see above). -/
opaque init.«8».impl [GooseExts] [GoGlobalContext] : val

/-- `Stack(buf []byte, all bool) int` (go1.26.11 `runtime/mprof.go:1701`): formats the calling
goroutine's stack trace (with `all`, every goroutine's, after `stopTheWorld`) into `buf` with the
runtime's `traceback`, and returns the number of bytes written. Goose translates its body, but the body
calls `getg` and `sys.GetCallerPC`/`GetCallerSP` (compiler intrinsics, no Go body), `systemstack`
(assembly), `stopTheWorld` and the traceback walk over the binary's tables: runtime internals the
semantics does not have. net/http's `(*conn).serve` calls it
when a handler panics (go1.26.11 `net/http/server.go:1900`). **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Stack.impl [GooseExts] [GoGlobalContext] : val

end code
end runtime

end Perennial
