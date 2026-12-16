/-
Trusted definitions of `reflect`, in namespace `reflect` like the generated package: the `opaque` bodies of
`Copy`, `DeepEqual`, `Value.Addr` and `rtype.String` (`Perennial/Code/reflect.toml`, etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace reflect
section code

/-- `Copy(dst, src Value) int` (go1.26.11 `reflect/value.go`): checks the kinds and element types, then `typedslicecopy` over the slices' (or arrays', or string's) memory; not in the reflect model. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Copy.impl [GooseExts] [GoGlobalContext] : val

/-- `DeepEqual(x, y any) bool` (`reflect/deepequal.go`): `deepValueEqual` over the values' memory, with a visited set of unsafe pointers; not in the reflect model. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque DeepEqual.impl [GooseExts] [GoGlobalContext] : val

/-- `(Value).Addr() Value` (`reflect/value.go`): panics unless the value is addressable (`flagAddr`), else a pointer `Value` to it; not in the reflect model. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque Value.Addr.impl [GooseExts] [GoGlobalContext] : val

/-- `(*rtype).String() string` (`reflect/type.go`): the type's name from the runtime's type data (`t.nameOff(t.t.Str)`), without the leading `*` marker; not in the reflect model. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque rtype.String.impl [GooseExts] [GoGlobalContext] : val

end code
end reflect

end Perennial
