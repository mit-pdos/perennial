// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The scalar and pointer getters of Value (real: reflect/value.go, go1.26.11
// lines 281-291 for Bool, 1444-1472 for CanInt and Int, 2441-2456 for String,
// 2530-2560 for CanUint and Uint, 2597-2637 for UnsafePointer) over the
// primitives of internal/reflectcore.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
	"unsafe"
)

// Bool returns v's underlying value.
// It panics if v's kind is not [Bool].
//
// MODEL: a Bool type is not direct (flagIndir is set), so v.ptr holds *T;
// Load reads it and ConvertAt converts it to bool (identical underlying type).
func (v Value) Bool() bool {
	// panicNotBool is split out to keep Bool inlineable.
	if v.kind() != Bool {
		v.panicNotBool()
	}
	return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*bool)(nil)).(bool)
}

func (v Value) panicNotBool() {
	v.mustBe(Bool)
}

// CanInt reports whether Int can be used without panicking.
func (v Value) CanInt() bool {
	switch v.kind() {
	case Int, Int8, Int16, Int32, Int64:
		return true
	default:
		return false
	}
}

// Int returns v's underlying value, as an int64.
// It panics if v's Kind is not [Int], [Int8], [Int16], [Int32], or [Int64].
//
// MODEL: signed integer types are not direct (flagIndir is set), so v.ptr
// holds *T; Load reads it and ConvertAt converts it to int64 (integer
// conversion, sign-extending narrower widths as real's int64(*(*intN)(p))
// does).
func (v Value) Int() int64 {
	switch v.kind() {
	case Int, Int8, Int16, Int32, Int64:
		return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*int64)(nil)).(int64)
	}
	panic(&ValueError{"reflect.Value.Int", v.kind()})
}

// String returns the string v's underlying value, as a string.
// String is a special case because of Go's String method convention.
// Unlike the other getters, it does not panic if v's Kind is not [String].
// Instead, it returns a string of the form "<T value>" where T is v's type.
// The fmt package treats Values specially. It does not call their String
// method implicitly but instead prints the concrete values they hold.
//
// MODEL: a String type is not direct (flagIndir is set), so v.ptr holds *T;
// Load reads it and ConvertAt converts it to string (identical underlying
// type). For other valid kinds, stringNonString calls v.Type().String()
// (unmodelled rtype.String).
func (v Value) String() string {
	// stringNonString is split out to keep String inlineable for string kinds.
	if v.kind() == String {
		return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*string)(nil)).(string)
	}
	return v.stringNonString()
}

func (v Value) stringNonString() string {
	if v.kind() == Invalid {
		return "<invalid Value>"
	}
	// If you call String on a reflect.Value of other type, it's better to
	// print something than to panic. Useful in debugging.
	return "<" + v.Type().String() + " Value>"
}

// CanUint reports whether [Value.Uint] can be used without panicking.
func (v Value) CanUint() bool {
	switch v.kind() {
	case Uint, Uint8, Uint16, Uint32, Uint64, Uintptr:
		return true
	default:
		return false
	}
}

// Uint returns v's underlying value, as a uint64.
// It panics if v's Kind is not [Uint], [Uintptr], [Uint8], [Uint16], [Uint32], or [Uint64].
//
// MODEL: unsigned integer types are not direct (flagIndir is set), so v.ptr
// holds *T; Load reads it and ConvertAt converts it to uint64 (integer
// conversion, zero-extending narrower widths as real's uint64(*(*uintN)(p))
// does).
func (v Value) Uint() uint64 {
	switch v.kind() {
	case Uint, Uint8, Uint16, Uint32, Uint64, Uintptr:
		return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*uint64)(nil)).(uint64)
	}
	panic(&ValueError{"reflect.Value.Uint", v.kind()})
}

// UnsafePointer returns v's value as a [unsafe.Pointer].
// It panics if v's Kind is not [Chan], [Func], [Map], [Pointer], [Slice], [String] or [UnsafePointer].
//
// If v's Kind is [Func], the returned pointer is an underlying
// code pointer, but not necessarily enough to identify a
// single function uniquely. The only guarantee is that the
// result is zero if and only if v is a nil func Value.
//
// If v's Kind is [Slice], the returned pointer is to the first
// element of the slice. If the slice is nil the returned value
// is nil.  If the slice is empty but non-nil the return value is non-nil.
//
// If v's Kind is [String], the returned pointer is to the first
// element of the underlying bytes of string.
//
// MODEL: only the kinds Pointer and UnsafePointer are modelled: real's
// v.pointer() (the data word, loaded through v.ptr if flagIndir is set) is
// the data (v.ptr, or Load of it), converted to unsafe.Pointer (ConvertAt: Go
// converts a pointer type, and an unsafe.Pointer type, to unsafe.Pointer,
// keeping the address). Real's not-in-heap branch (!v.typ().Pointers(): a
// pointer to a not-in-heap type) does not arise: no type of the model is
// not-in-heap (New). The other kinds real accepts are
// stuck: a channel's, a map's and a function's data word, a slice's and a
// string's data pointer have no primitive. The panic on any other kind is
// real's.
func (v Value) UnsafePointer() unsafe.Pointer {
	k := v.kind()
	switch k {
	case Pointer, UnsafePointer:
		ptr := v.ptr
		if v.flag&flagIndir != 0 {
			ptr = reflectcore.Load(ptr)
		}
		return reflectcore.ConvertAt(ptr, (*unsafe.Pointer)(nil)).(unsafe.Pointer)
	case Chan, Map, Func, Slice, String:
		gomodel.Stuck()
	}
	panic(&ValueError{"reflect.Value.UnsafePointer", v.kind()})
}
