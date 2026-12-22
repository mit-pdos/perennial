// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Value getters used by fmt (real: reflect/value.go, go1.26.11 lines
// 293-326, 1203-1214 and 1383-1394).

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// MODEL: Bytes compares against the token (*[]byte)(nil). Slices are indirect,
// so Load reads the slice header, preserving the backing array.
func (v Value) Bytes() []byte {
	if v.typ_ == (*[]byte)(nil) {
		return reflectcore.Load(v.ptr).([]byte)
	}
	return v.bytesSlow()
}

// MODEL: ConvertAt converts a defined slice type with underlying type
// []byte to []byte. A distinct defined element type and an addressable
// byte array need an aliasing view that reflectcore cannot construct.
func (v Value) bytesSlow() []byte {
	switch v.kind() {
	case Slice:
		elem := reflectcore.TypeElem(v.typ())
		if Kind(reflectcore.TypeKind(elem)) != Uint8 {
			panic("reflect.Value.Bytes of non-byte slice")
		}
		if elem != (*byte)(nil) {
			gomodel.Stuck()
		}
		return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*[]byte)(nil)).([]byte)
	case Array:
		if Kind(reflectcore.TypeKind(reflectcore.TypeElem(v.typ()))) != Uint8 {
			panic("reflect.Value.Bytes of non-byte array")
		}
		if !v.CanAddr() {
			panic("reflect.Value.Bytes of unaddressable byte array")
		}
		gomodel.Stuck()
	}
	panic(&ValueError{"reflect.Value.Bytes", v.kind()})
}

// MODEL: Complex keeps the wrong-kind panic. There are no complex loads or complex64 to complex128
// conversion. Both successful cases are stuck.
func (v Value) Complex() complex128 {
	switch v.kind() {
	case Complex64, Complex128:
		gomodel.Stuck()
	}
	panic(&ValueError{"reflect.Value.Complex", v.kind()})
}

// MODEL: Float reads both indirect kinds with Load and then uses
// ConvertAt to widen float32 or preserve float64, including defined types.
func (v Value) Float() float64 {
	switch v.kind() {
	case Float32, Float64:
		return reflectcore.ConvertAt(reflectcore.Load(v.ptr), (*float64)(nil)).(float64)
	}
	panic(&ValueError{"reflect.Value.Float", v.kind()})
}
