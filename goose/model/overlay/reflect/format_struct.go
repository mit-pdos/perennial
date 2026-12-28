// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Struct access in reflect/value.go, go1.26.11 lines 1262-1326, 1351-1360 and 1953-1959.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// Field returns the i'th field of the struct v.
// It panics if v's Kind is not [Struct] or i is out of range.
//
// MODEL: add(v.ptr, field.Offset) is FieldRefAt, the field's address typed *F
// in any (stuck for a blank field, and for an unexported one unless v's type is
// one go.privateFieldsSeen lists: sync/atomic.Value). A field of a direct struct (flagIndir
// unset: v.ptr is the struct itself, not an address) is not modelled.
func (v Value) Field(i int) Value {
	if v.kind() != Struct {
		panic(&ValueError{"reflect.Value.Field", v.kind()})
	}
	if uint(i) >= uint(reflectcore.TypeNumField(v.typ())) {
		panic("reflect: Field index out of range")
	}
	typ := reflectcore.TypeFieldType(v.typ(), i)

	// Inherit permission bits from v, but clear flagEmbedRO.
	fl := v.flag&(flagStickyRO|flagIndir|flagAddr) | flag(reflectcore.TypeKind(typ))
	// Using an unexported field forces flagRO.
	if !isExportedField(reflectcore.TypeFieldName(v.typ(), i)) {
		if reflectcore.TypeFieldEmbedded(v.typ(), i) {
			fl |= flagEmbedRO
		} else {
			fl |= flagStickyRO
		}
	}
	if fl&flagIndir == 0 {
		gomodel.Stuck()
	}
	return Value{typ, reflectcore.FieldRefAt(v.ptr, i), fl}
}

// isExportedField is whether a field of this name is exported: whether the
// name starts with an upper-case letter.
//
// MODEL: an addition: the bit the compiler sets in the field's name
// (abi.Name.IsExported). A name whose first letter is not ASCII is not
// modelled.
func isExportedField(name string) bool {
	c := name[0]
	if c >= 0x80 {
		gomodel.Stuck()
	}
	return 'A' <= c && c <= 'Z'
}

// MODEL: NumField uses the same kind check and TypeNumField for len(tt.Fields).
func (v Value) NumField() int {
	v.mustBe(Struct)
	return reflectcore.TypeNumField(v.typ())
}

// FieldByIndex returns the nested field corresponding to index.
// It panics if evaluation requires stepping through a nil
// pointer or a field that is not a struct.
func (v Value) FieldByIndex(index []int) Value {
	if len(index) == 1 {
		return v.Field(index[0])
	}
	v.mustBe(Struct)
	for i, x := range index {
		if i > 0 {
			if v.Kind() == Pointer && Kind(reflectcore.TypeKind(reflectcore.TypeElem(v.typ()))) == Struct {
				if v.IsNil() {
					panic("reflect: indirection through nil pointer to embedded struct")
				}
				v = v.Elem()
			}
		}
		v = v.Field(x)
	}
	return v
}

// FieldByName returns the struct field with the given name.
// It returns the zero Value if no field was found.
// It panics if v's Kind is not [Struct].
func (v Value) FieldByName(name string) Value {
	v.mustBe(Struct)
	if f, ok := toRType(v.typ()).FieldByName(name); ok {
		return v.FieldByIndex(f.Index)
	}
	return Value{}
}
