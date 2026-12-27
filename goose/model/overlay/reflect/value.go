// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// Value is the reflection interface to a Go value.
//
// Not all methods apply to all kinds of values. Restrictions,
// if any, are noted in the documentation for each method.
// Use the Kind method to find out the kind of value before
// calling kind-specific methods. Calling a method
// inappropriate to the kind of type causes a run time panic.
//
// The zero Value represents no value.
// Its [Value.IsValid] method returns false, its Kind method returns [Invalid],
// its String method returns "<invalid Value>", and all other methods panic.
// Most functions and methods never return an invalid value.
// If one does, its documentation states the conditions explicitly.
//
// A Value can be used concurrently by multiple goroutines provided that
// the underlying Go value can be used concurrently for the equivalent
// direct operations.
//
// To compare two Values, compare the results of the Interface method.
// Using == on two Values does not compare the underlying values
// they represent.
type Value struct {
	// typ_ holds the type of the value represented by a Value.
	// Access using the typ method to avoid escape of v.
	//
	// MODEL: the type's token (internal/reflectcore); nil for the zero Value.
	typ_ any

	// Pointer-valued data or, if flagIndir is set, pointer to data.
	// Valid when either flagIndir is set or typ.pointers() is true.
	//
	// MODEL: if flagIndir is set, a pointer-any *T to the data (of type T);
	// else the data itself, a T (only for a type T that isDirectIface).
	ptr any

	// flag holds metadata about the value.
	//
	// The lowest five bits give the Kind of the value, mirroring typ.Kind().
	//
	// The next set of bits are flag bits:
	//	- flagStickyRO: obtained via unexported not embedded field, so read-only
	//	- flagEmbedRO: obtained via unexported embedded field, so read-only
	//	- flagIndir: val holds a pointer to the data
	//	- flagAddr: v.CanAddr is true (implies flagIndir and ptr is non-nil)
	//	- flagMethod: v is a method value.
	// If !typ.IsDirectIface(), code can assume that flagIndir is set.
	//
	// The remaining 22+ bits give a method number for method values.
	// If flag.kind() != Func, code can assume that flagMethod is unset.
	flag

	// A method value represents a curried method invocation
	// like r.Read for some receiver r. The typ+val+flag bits describe
	// the receiver r, but the flag's Kind bits say Func (methods are
	// functions), and the top bits of the flag give the method number
	// in r's type's method table.
}

type flag uintptr

const (
	flagKindWidth        = 5 // there are 27 kinds
	flagKindMask    flag = 1<<flagKindWidth - 1
	flagStickyRO    flag = 1 << 5
	flagEmbedRO     flag = 1 << 6
	flagIndir       flag = 1 << 7
	flagAddr        flag = 1 << 8
	flagMethod      flag = 1 << 9
	flagMethodShift      = 10
	flagRO          flag = flagStickyRO | flagEmbedRO
)

func (f flag) kind() Kind {
	return Kind(f & flagKindMask)
}

func (f flag) ro() flag {
	if f&flagRO != 0 {
		return flagStickyRO
	}
	return 0
}

// typ returns the *abi.Type stored in the Value. This method is fast,
// but it doesn't always return the correct type for the Value.
// See abiType and Type, which do return the correct type.
//
// MODEL: the token typ_.
func (v Value) typ() any {
	return v.typ_
}

// packEface converts v to the empty interface.
func packEface(v Value) any {
	return packEfaceData(v)
}

// packEfaceData is a helper that packs the Data part of an interface,
// if v were to be stored in an interface.
//
// MODEL: the whole interface (a GooseLang interface value holds the data, not
// a data word); Load copies the data out, as real copies an addressable value.
func packEfaceData(v Value) any {
	t := v.typ()
	switch {
	case !isDirectIface(t):
		if v.flag&flagIndir == 0 {
			panic("bad indir")
		}
		// Value is indirect, and so is the interface we're making.
		return reflectcore.Load(v.ptr)
	case v.flag&flagIndir != 0:
		// Value is indirect, but interface is direct. We need
		// to load the data at v.ptr into the interface data word.
		return reflectcore.Load(v.ptr)
	default:
		// Value is direct, and so is the interface.
		return v.ptr
	}
}

// unpackEface converts the empty interface i to a Value.
//
// MODEL: an indirect value is boxed (a new variable holding i's value).
func unpackEface(i any) Value {
	if i == nil {
		return Value{}
	}
	t := reflectcore.TokOf(i)
	f := flag(reflectcore.TypeKind(t))
	if !isDirectIface(t) {
		f |= flagIndir
		return Value{t, reflectcore.Box(i), f}
	}
	return Value{t, i, f}
}

// A ValueError occurs when a Value method is invoked on
// a [Value] that does not support it. Such cases are documented
// in the description of each method.
type ValueError struct {
	Method string
	Kind   Kind
}

func (e *ValueError) Error() string {
	if e.Kind == 0 {
		return "reflect: call of " + e.Method + " on zero Value"
	}
	return "reflect: call of " + e.Method + " on " + e.Kind.String() + " Value"
}

// valueMethodName returns the name of the exported calling method on Value.
//
// MODEL: stuck. Real's body walks the stack with runtime.Callers, which
// the model has, but importing runtime makes reflect's initializer run
// runtime's, which is not modelled.
func valueMethodName() string {
	gomodel.Stuck()
	panic("unreachable")
}

// mustBe panics if f's kind is not expected.
// Making this a method on flag instead of on Value
// (and embedding flag in Value) means that we can write
// the very clear v.mustBe(Bool) and have it compile into
// v.flag.mustBe(Bool), which will only bother to copy the
// single important word for the receiver.
func (f flag) mustBe(expected Kind) {
	// TODO(mvdan): use f.kind() again once mid-stack inlining gets better
	if Kind(f&flagKindMask) != expected {
		panic(&ValueError{valueMethodName(), f.kind()})
	}
}

// mustBeExported panics if f records that the value was obtained using
// an unexported field.
func (f flag) mustBeExported() {
	if f == 0 || f&flagRO != 0 {
		f.mustBeExportedSlow()
	}
}

func (f flag) mustBeExportedSlow() {
	if f == 0 {
		panic(&ValueError{valueMethodName(), Invalid})
	}
	if f&flagRO != 0 {
		panic("reflect: " + valueMethodName() + " using value obtained using unexported field")
	}
}

// mustBeAssignable panics if f records that the value is not assignable,
// which is to say that either it was obtained using an unexported field
// or it is not addressable.
func (f flag) mustBeAssignable() {
	if f&flagRO != 0 || f&flagAddr == 0 {
		f.mustBeAssignableSlow()
	}
}

func (f flag) mustBeAssignableSlow() {
	if f == 0 {
		panic(&ValueError{valueMethodName(), Invalid})
	}
	// Assignable if addressable and not read-only.
	if f&flagRO != 0 {
		panic("reflect: " + valueMethodName() + " using value obtained using unexported field")
	}
	if f&flagAddr == 0 {
		panic("reflect: " + valueMethodName() + " using unaddressable value")
	}
}

// Addr returns a pointer value representing the address of v.
// It panics if [Value.CanAddr] returns false.
// Addr is typically used to obtain a pointer to a struct field
// or slice element in order to call a method that requires a
// pointer receiver.
//
// MODEL: ptrTo is PtrTok. No type of the model is not-in-heap, so the pointer
// type is direct and v.ptr (already *T since flagAddr implies flagIndir) is
// the pointer Value's data.
func (v Value) Addr() Value {
	if v.flag&flagAddr == 0 {
		panic("reflect.Value.Addr of unaddressable value")
	}
	// Preserve flagRO instead of using v.flag.ro() so that
	// v.Addr().Elem() is equivalent to v (#32772)
	fl := v.flag & flagRO
	return Value{reflectcore.PtrTok(v.typ()), v.ptr, fl | flag(Pointer)}
}

// CanAddr reports whether the value's address can be obtained with [Value.Addr].
// Such values are called addressable. A value is addressable if it is
// an element of a slice, an element of an addressable array,
// a field of an addressable struct, or the result of dereferencing a pointer.
// If CanAddr returns false, calling [Value.Addr] will panic.
func (v Value) CanAddr() bool {
	return v.flag&flagAddr != 0
}

// CanSet reports whether the value of v can be changed.
// A [Value] can be changed only if it is addressable and was not
// obtained by the use of unexported struct fields.
// If CanSet returns false, calling [Value.Set] or any type-specific
// setter (e.g., [Value.SetBool], [Value.SetInt]) will panic.
func (v Value) CanSet() bool {
	return v.flag&(flagAddr|flagRO) == flagAddr
}

// Elem returns the value that the interface v contains
// or that the pointer v points to.
// It panics if v's Kind is not [Interface] or [Pointer].
// It returns the zero Value if v is nil.
func (v Value) Elem() Value {
	k := v.kind()
	switch k {
	case Interface:
		x := unpackEface(packIfaceValueIntoEmptyIface(v))
		if x.flag != 0 {
			x.flag |= v.flag.ro()
		}
		return x
	case Pointer:
		ptr := v.ptr
		if v.flag&flagIndir != 0 {
			ptr = reflectcore.Load(ptr)
		}
		// The returned value's address is v's value.
		if reflectcore.EqNilAt(ptr) {
			return Value{}
		}
		typ := reflectcore.TypeElem(v.typ())
		fl := v.flag&flagRO | flagIndir | flagAddr
		fl |= flag(reflectcore.TypeKind(typ))
		return Value{typ, reflectcore.ConvertAt(ptr, reflectcore.PtrTok(typ)), fl}
	}
	panic(&ValueError{"reflect.Value.Elem", v.kind()})
}

// CanInterface reports whether [Value.Interface] can be used without panicking.
func (v Value) CanInterface() bool {
	if v.flag == 0 {
		panic(&ValueError{"reflect.Value.CanInterface", Invalid})
	}
	return v.flag&flagRO == 0
}

// Interface returns v's current value as an interface{}.
// It is equivalent to:
//
//	var i interface{} = (v's underlying value)
//
// It panics if the Value was obtained by accessing
// unexported struct fields.
func (v Value) Interface() (i any) {
	return valueInterface(v, true)
}

func valueInterface(v Value, safe bool) any {
	if v.flag == 0 {
		panic(&ValueError{"reflect.Value.Interface", Invalid})
	}
	if safe && v.flag&flagRO != 0 {
		// Do not allow access to unexported values via Interface,
		// because they might be pointers that should not be
		// writable or methods or function that should not be callable.
		panic("reflect.Value.Interface: cannot return value obtained from unexported field or method")
	}
	if v.flag&flagMethod != 0 {
		v = makeMethodValue("Interface", v)
	}

	if v.kind() == Interface {
		// Special case: return the element inside the interface.
		return packIfaceValueIntoEmptyIface(v)
	}

	return packEface(v)
}

// packIfaceValueIntoEmptyIface converts an interface Value into an empty interface.
//
// Precondition: v.kind() == Interface
//
// MODEL: the interface value *v.ptr, converted to any (for both layouts).
func packIfaceValueIntoEmptyIface(v Value) any {
	return reflectcore.Load(v.ptr)
}

// IsNil reports whether its argument v is nil. The argument must be
// a chan, func, interface, map, pointer, or slice value; if it is
// not, IsNil panics. Note that IsNil is not always equivalent to a
// regular comparison with nil in Go. For example, if v was created
// by calling [ValueOf] with an uninitialized interface variable i,
// i==nil will be true but v.IsNil will panic as v will be the zero
// Value.
func (v Value) IsNil() bool {
	k := v.kind()
	switch k {
	case Chan, Func, Map, Pointer, UnsafePointer:
		if v.flag&flagMethod != 0 {
			return false
		}
		ptr := v.ptr
		if v.flag&flagIndir != 0 {
			ptr = reflectcore.Load(ptr)
		}
		return reflectcore.EqNilAt(ptr)
	case Interface:
		// Interface is always bigger than a word; assume flagIndir.
		return reflectcore.Load(v.ptr) == nil
	case Slice:
		// Slice is always bigger than a word; assume flagIndir.
		return reflectcore.EqNilAt(reflectcore.Load(v.ptr))
	}
	panic(&ValueError{"reflect.Value.IsNil", v.kind()})
}

// IsValid reports whether v represents a value.
// It returns false if v is the zero Value.
// If [Value.IsValid] returns false, all other methods except String panic.
// Most functions and methods never return an invalid Value.
// If one does, its documentation states the conditions explicitly.
func (v Value) IsValid() bool {
	return v.flag != 0
}

// Kind returns v's Kind.
// If v is the zero Value ([Value.IsValid] returns false), Kind returns Invalid.
func (v Value) Kind() Kind {
	return v.kind()
}

// Type returns v's type.
func (v Value) Type() Type {
	if v.flag != 0 && v.flag&flagMethod == 0 {
		return toRType(v.typ_)
	}
	return v.typeSlow()
}

func (v Value) typeSlow() Type {
	return toRType(v.abiTypeSlow())
}

func (v Value) abiTypeSlow() any {
	if v.flag == 0 {
		panic(&ValueError{"reflect.Value.Type", Invalid})
	}

	if v.flag&flagMethod == 0 {
		return v.typ()
	}

	// Method value.
	// v.typ describes the receiver, not the method type.
	//
	// MODEL: method values are not modelled.
	gomodel.Stuck()
	panic("unreachable")
}

// Indirect returns the value that v points to.
// If v is a nil pointer, Indirect returns a zero Value.
// If v is not a pointer, Indirect returns v.
func Indirect(v Value) Value {
	if v.Kind() != Pointer {
		return v
	}
	return v.Elem()
}

// ValueOf returns a new Value initialized to the concrete value
// stored in the interface i. ValueOf(nil) returns the zero Value.
func ValueOf(i any) Value {
	if i == nil {
		return Value{}
	}
	return unpackEface(i)
}

// slicePtr is v.ptr, a pointer-any to the slice v of type S, as a
// pointer-any of type *[]E for S's underlying type []E: the same variable.
//
// MODEL: an addition; real reads v.ptr as an *unsafeheader.Slice.
func (v Value) slicePtr() any {
	return reflectcore.ConvertAt(v.ptr, reflectcore.PtrTok(reflectcore.TypeUnderlying(v.typ())))
}

// Cap returns v's capacity.
// It panics if v's Kind is not [Array], [Chan], [Slice] or pointer to [Array].
//
// MODEL: a slice's capacity is SliceCap of slicePtr, where real reads the
// Cap of v.ptr as an *unsafeheader.Slice.
func (v Value) Cap() int {
	// capNonSlice is split out to keep Cap inlineable for slice kinds.
	if v.kind() == Slice {
		return reflectcore.SliceCap(reflectcore.TypeElem(v.typ()), v.slicePtr())
	}
	return v.capNonSlice()
}

// capNonSlice is Cap for a v whose Kind is not [Slice].
//
// MODEL: a channel's capacity is not modelled.
func (v Value) capNonSlice() int {
	k := v.kind()
	switch k {
	case Array:
		return reflectcore.TypeLen(v.typ())
	case Chan:
		gomodel.Stuck()
	case Ptr:
		if Kind(reflectcore.TypeKind(reflectcore.TypeElem(v.typ()))) == Array {
			return reflectcore.TypeLen(reflectcore.TypeElem(v.typ()))
		}
		panic("reflect: call of reflect.Value.Cap on ptr to non-array Value")
	}
	panic(&ValueError{"reflect.Value.Cap", v.kind()})
}

// Index returns v's i'th element.
// It panics if v's Kind is not [Array], [Slice], or [String] or i is out of range.
//
// MODEL: an element of an array or a string is not modelled; arrayAt is
// SliceIndex, the element's address typed *E in any.
func (v Value) Index(i int) Value {
	switch v.kind() {
	case Array:
		gomodel.Stuck()

	case Slice:
		// Element flag same as Elem of Pointer.
		// Addressable, indirect, possibly read-only.
		typ := reflectcore.TypeElem(v.typ())
		s := v.slicePtr()
		if uint(i) >= uint(reflectcore.SliceLen(typ, s)) {
			panic("reflect: slice index out of range")
		}
		val := reflectcore.SliceIndex(typ, s, i)
		fl := flagAddr | flagIndir | v.flag.ro() | flag(reflectcore.TypeKind(typ))
		return Value{typ, val, fl}

	case String:
		gomodel.Stuck()
	}
	panic(&ValueError{"reflect.Value.Index", v.kind()})
}

// Len returns v's length.
// It panics if v's Kind is not [Array], [Chan], [Map], [Slice], [String], or pointer to [Array].
//
// MODEL: a slice's length is SliceLen of slicePtr, where real reads the Len
// of v.ptr as an *unsafeheader.Slice.
func (v Value) Len() int {
	// lenNonSlice is split out to keep Len inlineable for slice kinds.
	if v.kind() == Slice {
		return reflectcore.SliceLen(reflectcore.TypeElem(v.typ()), v.slicePtr())
	}
	return v.lenNonSlice()
}

// lenNonSlice is Len for a v whose Kind is not [Slice].
//
// MODEL: a map's length is MapLen of mapData, where real calls maplen on
// v.pointer(). The length of a channel or a string is not modelled.
func (v Value) lenNonSlice() int {
	switch k := v.kind(); k {
	case Array:
		return reflectcore.TypeLen(v.typ())
	case Chan, String:
		gomodel.Stuck()
	case Map:
		t := v.typ()
		return reflectcore.MapLen(reflectcore.TypeKey(t), reflectcore.TypeElem(t), v.mapData())
	case Ptr:
		if Kind(reflectcore.TypeKind(reflectcore.TypeElem(v.typ()))) == Array {
			return reflectcore.TypeLen(reflectcore.TypeElem(v.typ()))
		}
		panic("reflect: call of reflect.Value.Len on ptr to non-array Value")
	}
	panic(&ValueError{"reflect.Value.Len", v.kind()})
}

// Set assigns x to the value v.
// It panics if [Value.CanSet] returns false.
// As in Go, x's value must be assignable to v's type and
// must not be derived from an unexported field.
//
// MODEL: typedmemmove, typedmemclr and the store of the data word are Store
// (Zero's indirect Value holds a new zero variable, not zeroVal: the store is
// the same).
func (v Value) Set(x Value) {
	v.mustBeAssignable()
	x.mustBeExported() // do not let unexported x leak
	var target any
	if v.kind() == Interface {
		target = v.ptr
	}
	x = x.assignTo("reflect.Set", v.typ(), target)
	if x.flag&flagIndir != 0 {
		reflectcore.Store(v.ptr, reflectcore.Load(x.ptr))
	} else {
		reflectcore.Store(v.ptr, x.ptr)
	}
}

// SetLen sets v's length to n.
// It panics if v's Kind is not [Slice], or if n is negative or
// greater than the capacity of the slice,
// or if [Value.CanSet] returns false.
//
// MODEL: the store of s.Len is SliceSetLen.
func (v Value) SetLen(n int) {
	v.mustBeAssignable()
	v.mustBe(Slice)
	t := reflectcore.TypeElem(v.typ())
	s := v.slicePtr()
	if uint(n) > uint(reflectcore.SliceCap(t, s)) {
		panic("reflect: slice length out of range in SetLen")
	}
	reflectcore.SliceSetLen(t, s, n)
}

// Grow increases the slice's capacity, if necessary, to guarantee space for
// another n elements. After Grow(n), at least n elements can be appended
// to the slice without another allocation.
//
// It panics if v's Kind is not a [Slice], or if n is negative or too large to
// allocate the memory, or if [Value.CanSet] returns false.
func (v Value) Grow(n int) {
	v.mustBeAssignable()
	v.mustBe(Slice)
	v.grow(n)
}

// grow is identical to Grow but does not check for assignability.
//
// MODEL: growslice (reflect_growslice: slices.Grow, for len+n > cap) is
// SliceGrow.
func (v Value) grow(n int) {
	t := reflectcore.TypeElem(v.typ())
	p := v.slicePtr()
	switch {
	case n < 0:
		panic("reflect.Value.Grow: negative len")
	case reflectcore.SliceLen(t, p)+n < 0:
		panic("reflect.Value.Grow: slice overflow")
	case reflectcore.SliceLen(t, p)+n > reflectcore.SliceCap(t, p):
		reflectcore.SliceGrow(t, p, n)
	}
}

// extendSlice extends a slice by n elements.
//
// Unlike Value.grow, which modifies the slice in place and
// does not change the length of the slice in place,
// extendSlice returns a new slice value with the length
// incremented by the number of specified elements.
//
// MODEL: the shallow copy of the slice header is a new variable holding v's
// slice (Box of Load); s.Len += n is SliceSetLen.
func (v Value) extendSlice(n int) Value {
	v.mustBeExported()
	v.mustBe(Slice)

	// Shallow copy the slice header to avoid mutating the source slice.
	v.ptr = reflectcore.Box(reflectcore.Load(v.ptr))
	v.flag = flagIndir | flag(Slice) // equivalent flag to MakeSlice

	v.grow(n) // fine to treat as assignable since we allocate a new slice header
	t := reflectcore.TypeElem(v.typ())
	s := v.slicePtr()
	reflectcore.SliceSetLen(t, s, reflectcore.SliceLen(t, s)+n)
	return v
}

// Append appends the values x to a slice s and returns the resulting slice.
// As in Go, each x's value must be assignable to the slice's element type.
func Append(s Value, x ...Value) Value {
	s.mustBe(Slice)
	n := s.Len()
	s = s.extendSlice(len(x))
	for i, v := range x {
		s.Index(n + i).Set(v)
	}
	return s
}

// MakeSlice creates a new zero-initialized slice value
// for the specified slice type, length, and capacity.
//
// MODEL: unsafe_NewArray and the slice header are MakeSliceAt at the element
// type, converted to typ (ConvertAt), in a new variable (Box). typ.(*rtype)
// is typeTok.
func MakeSlice(typ Type, len, cap int) Value {
	if typ.Kind() != Slice {
		panic("reflect.MakeSlice of non-slice type")
	}
	if len < 0 {
		panic("reflect.MakeSlice: negative len")
	}
	if cap < 0 {
		panic("reflect.MakeSlice: negative cap")
	}
	if len > cap {
		panic("reflect.MakeSlice: len > cap")
	}

	t := typeTok(typ)
	s := reflectcore.ConvertAt(reflectcore.MakeSliceAt(reflectcore.TypeElem(t), len, cap), t)
	return Value{t, reflectcore.Box(s), flagIndir | flag(Slice)}
}

// Zero returns a Value representing the zero value for the specified type.
// The result is different from the zero value of the Value struct,
// which represents no value at all.
// For example, Zero(TypeOf(42)) returns a Value with Kind [Int] and value 0.
// The returned value is neither addressable nor settable.
//
// MODEL: typ.(*rtype) is typeTok. An indirect zero Value holds a new zero
// variable (Alloc) for every size, where real shares runtime.zeroVal below
// abi.ZeroValSize: the Value is not addressable, so nothing writes through
// it. A direct one holds the zero value itself, where real's data word is nil.
func Zero(typ Type) Value {
	if typ == nil {
		panic("reflect: Zero(nil)")
	}
	t := typeTok(typ)
	fl := flag(reflectcore.TypeKind(t))
	if !isDirectIface(t) {
		return Value{t, reflectcore.Alloc(t), fl | flagIndir}
	}
	return Value{t, reflectcore.Load(reflectcore.Alloc(t)), fl}
}

// New returns a Value representing a pointer to a new zero value
// for the specified type. That is, the returned Value's Type is [PointerTo](typ).
//
// MODEL: typ.(*rtype) is typeTok, ptrTo is PtrTok and unsafe_New is Alloc.
// No type of the model is not-in-heap, so the pointer type is direct and
// real's check never panics.
func New(typ Type) Value {
	if typ == nil {
		panic("reflect: New(nil)")
	}
	t := typeTok(typ)
	pt := reflectcore.PtrTok(t)
	ptr := reflectcore.Alloc(t)
	fl := flag(Pointer)
	return Value{pt, ptr, fl}
}

// typeTok is real's typ.(*rtype) of a non-nil Type, as the token of its type.
//
// MODEL: an addition. Real's assertion panics on any other implementation of
// Type (a struct embedding a Type has the promoted methods); the model's
// rtype is not a pointer type, so the panic's text would differ: stuck.
func typeTok(typ Type) any {
	rt, ok := typ.(rtype)
	if !ok {
		gomodel.Stuck()
	}
	return rt.tok()
}

// assignTo returns a value v that can be assigned directly to dst.
// It panics if v is not assignable to dst.
// For a conversion to an interface type, target, if not nil,
// is a suggested scratch space to use.
// target must be initialized memory (or nil).
//
// MODEL: dst is a token and target a pointer-any to a dst, or nil;
// unsafe_New is Alloc, and the store of x into *target (or ifaceE2I) is
// Store.
func (v Value) assignTo(context string, dst any, target any) Value {
	if v.flag&flagMethod != 0 {
		v = makeMethodValue(context, v)
	}

	switch {
	case directlyAssignable(dst, v.typ()):
		// Overwrite type so that they match.
		// Same memory layout, so no harm done.
		fl := v.flag&(flagAddr|flagIndir) | v.flag.ro()
		fl |= flag(reflectcore.TypeKind(dst))
		return Value{dst, v.ptr, fl}

	case implements(dst, v.typ()):
		if v.Kind() == Interface && v.IsNil() {
			// A nil ReadWriter passed to nil Reader is OK,
			// but using ifaceE2I below will panic.
			// Avoid the panic by returning a nil dst (e.g., Reader) explicitly.
			return Value{dst, nil, flag(Interface)}
		}
		x := valueInterface(v, false)
		if target == nil {
			target = reflectcore.Alloc(dst)
		}
		reflectcore.Store(target, x)
		return Value{dst, target, flagIndir | flag(Interface)}
	}

	// Failed.
	panic(context + ": value of type " + stringFor(v.typ()) + " is not assignable to type " + stringFor(dst))
}
