// Package reflectcore is the reflection primitives of the Go models of
// reflect: a package that the overlay adds to the standard library
// (Perennial/Code/internal/reflectcore.toml, replaces = ["*"]), so that the
// models can state each operation that Go cannot express without unsafe as
// a visible call.
//
// A token is the Go value any((*T)(nil)) for a type T: comparing two tokens
// with == compares the types, and a token is a map key. A pointer-any is
// any((*T)(p)), the address p of a T, typed; every primitive that reads only
// a type accepts either.
//
// Each exported function is a primitive stub: its GooseLang model is in
// Perennial/TrustedCode/internal/reflectcore.lean (an existing operation of
// the semantics at a type read from an interface value's dynamic type, or a
// fact about a type), and the Go body here is a placeholder that panics.
// The generic helpers of helpers.go are translated: a stub instantiates one
// at the dynamic type of its argument.
package reflectcore

// TokOf is the token of x's dynamic type (x is not nil): tokOf at that type.
func TokOf(x any) any {
	panic("reflectcore: primitive stub")
}

// Box is a pointer-any to a new variable holding x's dynamic value (x is
// not nil): box at x's dynamic type.
func Box(x any) any {
	panic("reflectcore: primitive stub")
}

// Load is the value *p of a pointer-any p, boxed in any: load at p's
// element type.
func Load(p any) any {
	panic("reflectcore: primitive stub")
}

// Alloc is a pointer-any to a new zero variable of t's type (t a token or
// pointer-any): alloc at that type.
func Alloc(t any) any {
	panic("reflectcore: primitive stub")
}

// PtrTok is the token of *T for t a token (or pointer-any) of T: ptrTok
// at T.
func PtrTok(t any) any {
	panic("reflectcore: primitive stub")
}

// Store stores x's dynamic value into *p for a pointer-any p (x is nil only
// when p's element type is an interface type, which then gets nil): store at
// p's element type.
func Store(p, x any) {
	panic("reflectcore: primitive stub")
}

// AssertOk is whether the type assertion x.(T) succeeds, for t a token (or
// pointer-any) of T: assertOk at T.
func AssertOk(t, x any) bool {
	panic("reflectcore: primitive stub")
}

// MakeSliceAt is make([]T, n, c), boxed in any, for t a token (or
// pointer-any) of T: makeSlice at T.
func MakeSliceAt(t any, n, c int) any {
	panic("reflectcore: primitive stub")
}

// SliceLen is len(*p) for a pointer-any p of type *[]T, t a token (or
// pointer-any) of T: sliceLen at T.
func SliceLen(t, p any) int {
	panic("reflectcore: primitive stub")
}

// SliceCap is cap(*p) for a pointer-any p of type *[]T, t a token (or
// pointer-any) of T: sliceCap at T.
func SliceCap(t, p any) int {
	panic("reflectcore: primitive stub")
}

// SliceIndex is the pointer-any &(*p)[i] for a pointer-any p of type *[]T,
// t a token (or pointer-any) of T: sliceIndex at T.
func SliceIndex(t, p any, i int) any {
	panic("reflectcore: primitive stub")
}

// SliceSetLen stores (*p)[:n] into *p for a pointer-any p of type *[]T, t a
// token (or pointer-any) of T: sliceSetLen at T.
func SliceSetLen(t, p any, n int) {
	panic("reflectcore: primitive stub")
}

// SliceGrow stores slices.Grow(*p, n) into *p for a pointer-any p of type
// *[]T, t a token (or pointer-any) of T, where len(*p)+n > cap(*p):
// sliceGrow at T.
func SliceGrow(t, p any, n int) {
	panic("reflectcore: primitive stub")
}

// MapLen is len(m) for m a map[K]E in any, k and e tokens (or pointer-anys)
// of K and E: mapLen at K, E.
func MapLen(k, e, m any) int {
	panic("reflectcore: primitive stub")
}

// MapEntries is the entries of m, a map[K]E in any, k and e tokens (or
// pointer-anys) of K and E: mapEntries at K, E.
func MapEntries(k, e, m any) (keys, elems []any) {
	panic("reflectcore: primitive stub")
}

// FieldRefAt is &(*p).f, a pointer-any to field i of the struct a
// pointer-any p points to: an exported field, or an unexported one, not blank,
// of one of the types go.privateFieldsSeen lists.
func FieldRefAt(p any, i int) any {
	panic("reflectcore: primitive stub")
}

// ConvertAt is the conversion U(x) of x's dynamic value to t's type U (t a
// token or pointer-any of U), boxed in any.
func ConvertAt(x, t any) any {
	panic("reflectcore: primitive stub")
}

// EqNilAt is x == nil at x's dynamic type, a pointer, slice, map, channel,
// function or unsafe.Pointer type.
func EqNilAt(x any) bool {
	panic("reflectcore: primitive stub")
}

// TypeKind is the reflect.Kind of t's type (t a token or pointer-any).
func TypeKind(t any) int {
	panic("reflectcore: primitive stub")
}

// TypeElem is the token of the element type of t's type: of a pointer,
// slice, array, channel or map type (its value type).
func TypeElem(t any) any {
	panic("reflectcore: primitive stub")
}

// TypeKey is the token of the key type of t's type, a map type.
func TypeKey(t any) any {
	panic("reflectcore: primitive stub")
}

// TypeLen is the length of t's type, an array type.
func TypeLen(t any) int {
	panic("reflectcore: primitive stub")
}

// TypeNumField is the number of fields of t's type, a struct type.
func TypeNumField(t any) int {
	panic("reflectcore: primitive stub")
}

// TypeFieldName is the name of field i of t's type, a struct type.
func TypeFieldName(t any, i int) string {
	panic("reflectcore: primitive stub")
}

// TypeFieldEmbedded is whether field i of t's type, a struct type, is
// embedded.
func TypeFieldEmbedded(t any, i int) bool {
	panic("reflectcore: primitive stub")
}

// TypeFieldType is the token of the type of field i of t's type, a struct
// type.
func TypeFieldType(t any, i int) any {
	panic("reflectcore: primitive stub")
}

// TypeUnderlying is the token of the underlying type of t's type.
func TypeUnderlying(t any) any {
	panic("reflectcore: primitive stub")
}

// TypeIdentByName is whether t's type is a defined type without type
// arguments, or a pointer to one.
func TypeIdentByName(t any) bool {
	panic("reflectcore: primitive stub")
}
