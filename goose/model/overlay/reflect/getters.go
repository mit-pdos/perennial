// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// The integer and pointer getters of Value (real: reflect/value.go, go1.26.11
// lines 1444-1472 for CanInt and Int, 2530-2563 for CanUint and Uint,
// 2597-2637 for UnsafePointer): UnsafePointer over the primitives of
// internal/reflectcore, the integer getters stuck.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
	"unsafe"
)

// CanInt, Int, CanUint and Uint (real: value.go lines 1444-1472, 2530-2563).
//
// MODEL: stuck (narrowing: Go returns or panics). They are reached in fmt only
// through fmt.intFromArg (a '*' width or precision whose argument is not an
// int), which no real user of the translated code is known to reach; a model
// would be faithful over reflectcore (Load, then ConvertAt to the underlying
// type), but is not kept without a use. Translated, so that a caller reaching
// them is stuck rather than names-only.
func (v Value) CanInt() bool {
	gomodel.Stuck()
	panic("unreachable")
}

func (v Value) Int() int64 {
	gomodel.Stuck()
	panic("unreachable")
}

func (v Value) CanUint() bool {
	gomodel.Stuck()
	panic("unreachable")
}

func (v Value) Uint() uint64 {
	gomodel.Stuck()
	panic("unreachable")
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
