/-
Trusted definitions of `log`, in namespace `log` like the generated package.
-/
module

public import Perennial.Golang.Defn.Pre

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace log
section code
variable [GooseExts] [GoGlobalContext]

def Printf.impl : val :=
  λ: "format" "vs", #()

/-- `Print(v ...any)` (`log/log.go`):

```go
func Print(v ...any) {
	std.output(0, 2, func(b []byte) []byte {
		return fmt.Append(b, v...)
	})
}
```

The model does nothing and returns, as `Println`'s. Go's `Print` formats the operands, writes one
line to the standard logger's output and returns, whatever the write returned (`output`'s error is
dropped). For operands that are strings (`log.Print("...")`, the call this model is for) no
`String` or `Error` method runs, nothing can panic, and the line written is the only effect: the
semantics does not model it. For other operands the model departs from Go as `Println`'s does: it
reads no operand and runs no method of one (`docs/KNOWN_LIMITATIONS.md`, "log"). -/
def Print.impl : val :=
  λ: "vs", #()

def Println.impl : val :=
  λ: "vs", #()

/-- The initializer of `std` (`log/log.go`), the standard logger:

```go
var std = New(os.Stderr, "", LstdFlags)
```

The model does nothing, and `std` is not allocated (goose emits no allocation for a trusted
variable: its `init` is its whole initialization), so a load or store of it is stuck, and
taking its address steps, to the address Go would give. Sound because Go's initializer has no
effect a proof can observe beyond the variable: `New` allocates a `Logger` and sets its
output, prefix and flags (`SetOutput` takes the logger's own new mutex): it cannot panic, and it
has no effect beyond the new logger and the variable. Translating it would need `os.Stderr`,
whose initializer (`NewFile(uintptr(syscall.Stderr), "/dev/stderr")`) wraps a file
descriptor; `os` is not translated. The readers of `std` (`Default`, `Print*`, `SetOutput`, ...,
and the closure that `init` stores) are not translated, and the models of `Printf`,
`Print` and `Println` above do not read it; a translated reader could not load the variable (nothing gives
a points-to for it). -/
def std.init : val :=
  λ: <>, #()

/-- `log`'s `init` function (`log/log.go`):

```go
func init() {
	internal.DefaultOutput = func(pc uintptr, data []byte) error {
		return std.output(pc, 0, func(buf []byte) []byte {
			return append(buf, data...)
		})
	}
}
```

The model does nothing. Go's `init` stores a closure into `log/internal.DefaultOutput`, the
output of `log/slog`'s default handler; it cannot panic. `log/slog` and `log/internal` are not
translated, so no translated code reads that variable. (goose translates this `init`, but
its proof cannot be done: the variable belongs to `log/internal`, and a package's `isPkgInit`
is persistent, so no ownership of another package's variable reaches `log`'s initializer.) -/
def init.«0».impl : val :=
  λ: <>, #()

/-- `Default() *Logger` (go1.26.11 `log/log.go`): `return std`. Not translated because `std` is trusted with no allocation (`std.init` above): a translated load of it would be stuck. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Default.impl [GooseExts] [GoGlobalContext] : val

/-- `(*Logger).Printf(format string, v ...any)` (`log/log.go`): `l.output(0, 2, func(b []byte) []byte { return fmt.Appendf(b, format, v...) })`; `output` reads `time.Now` and, under `Lshortfile`/`Llongfile`, `runtime.Caller` for the header, takes `l.outMu` and calls the logger's writer. Not translated. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Logger.Printf.impl [GooseExts] [GoGlobalContext] : val

/-- `(*Logger).Println(v ...any)` (`log/log.go`): `l.output(0, 2, func(b []byte) []byte { return fmt.Appendln(b, v...) })`, as `Printf`. Not translated. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Logger.Println.impl [GooseExts] [GoGlobalContext] : val

end code
end log

end Perennial
