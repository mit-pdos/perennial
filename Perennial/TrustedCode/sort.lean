/-
Trusted definitions of `sort`, in namespace `sort` like the generated package: the `opaque` body of
`SliceIsSorted` (`Perennial/Code/sort.toml`, etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace sort
section code

/-- `SliceIsSorted(x any, less func(i, j int) bool) bool` (go1.26.11 `sort/slice.go`): `rv := reflectlite.ValueOf(x); n := rv.Len()`, then `less(i, i-1)` for `i` from `n-1` down to 1. Not translated: `reflectlite.Value.Len` is outside the reflectlite model (`!Value.Len`). **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque SliceIsSorted.impl [GooseExts] [GoGlobalContext] : val

end code
end sort

end Perennial
