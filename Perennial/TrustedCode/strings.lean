/-
Trusted definitions of `strings`, in namespace `strings` like the generated package: the `opaque` body of
`ToLower` (`Perennial/Code/strings.toml`, etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace strings
section code

/-- `ToLower(s string) string` (`strings/strings.go`): an ASCII fast path over a `Builder`, else `Map(unicode.ToLower, s)`. Not translated, though goose translates it with `Map` and `unicode.ToLower`/`To`/`to`, all of whose callees are translated: `Map` calls `b.Grow(len(s)+utf8.UTFMax)`, which overflows (a `Grow` panic) for `len(s) > 2^63-5`, a length gc cannot allocate but the semantics does not bound. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque ToLower.impl [GooseExts] [GoGlobalContext] : val

end code
end strings

end Perennial
