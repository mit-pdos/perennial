/-
Trusted definitions of `encoding/binary`, in namespace `encoding.binary` like the generated package: the
`opaque` bodies of `dataSize` and `(*encoder).value` (`Perennial/Code/encoding/binary.toml`,
etcd-grove#94), `Write`'s reflection path.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace encoding.binary
section code

/-- `dataSize(v reflect.Value) int` (go1.26.11 `encoding/binary/binary.go:698`): the encoded size of a
value of fixed size, or -1; `Write` calls it on its reflection path (`binary.go:424`), for data the fast
path (`intDataSize`) does not cover. Goose translates it (its direct callees `Value.Kind`/`Len`/`Type`,
`Type.Elem` and the `structSize` `sync.Map`, `binary.go:692`, are modelled) and its helper `sizeof`, but
`sizeof` walks the type's fields with `rtype.NumField`/`Field`/`Len`/`Size`, which the reflect model
leaves unmodelled. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque dataSize.impl [GooseExts] [GoGlobalContext] : val

/-- `(*encoder).value(v reflect.Value)` (go1.26.11 `encoding/binary/binary.go:914`): encodes `v` into the
encoder's buffer by reflection, `Write`'s reflection path (`binary.go:431`). Goose rejects it: the
`real` and `imag` built-ins on `complex` values (`binary.go:967`). It also walks arrays, structs
(`NumField`, `Field`, `CanSet`, `Type().Field(i).Name`) and slices, reading the scalars with `v.Bool()`,
`v.Int()`, `v.Uint()`, `v.Float()`, `v.Complex()`, which the reflect model leaves unmodelled or stuck. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (etcd-grove#94). Perennial claims nothing about it: a client that calls it states what it relies on as its own trust-boundary assumption. -/
opaque encoder.value.impl [GooseExts] [GoGlobalContext] : val

end code
end encoding.binary

end Perennial
