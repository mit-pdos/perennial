// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Struct fields of a type, from reflect/type.go, go1.26.11 lines 772-778,
// 1080-1110, 1183-1222 and 1361-1392.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// A StructField describes a single field in a struct.
type StructField struct {
	// Name is the field name.
	Name string

	// PkgPath is the package path that qualifies a lower case (unexported)
	// field name. It is empty for upper case (exported) field names.
	// See https://golang.org/ref/spec#Uniqueness_of_identifiers
	PkgPath string

	Type      Type      // field type
	Tag       StructTag // field tag string
	Offset    uintptr   // offset within struct, in bytes
	Index     []int     // index sequence for Type.FieldByIndex
	Anonymous bool      // is an embedded field
}

// A StructTag is the tag string in a struct field.
type StructTag string

// staticInts is the model of the runtime's staticuint64s, a read-only table of 0, 1, ..., 255:
// Field points Index into it, so two fields with the same index share &Index[0].
var staticInts = newStaticInts()

func newStaticInts() []int {
	s := make([]int, 256)
	for i := 0; i < len(s); i++ {
		s[i] = i
	}
	return s
}

// MODEL: structType.Field, inlined. The field's tag, its offset and the package
// path of an unexported name are arbitrary: reflectcore has no primitive for
// them. (stringFor is names-only, so the first panic is not reached.) For i < 256
// Index is a slice of staticInts, and read-only from here on (StartRead): a write
// to it is stuck here, and a fatal fault in Go. For other i it is a new slice, which the
// caller may write, as in Go.
func (t rtype) Field(i int) StructField {
	if t.Kind() != Struct {
		panic("reflect: Field of non-struct type " + stringFor(t.t))
	}
	if i < 0 || i >= reflectcore.TypeNumField(t.t) {
		panic("reflect: Field index out of bounds")
	}
	var f StructField
	f.Type = toType(reflectcore.TypeFieldType(t.t, i))
	f.Name = reflectcore.TypeFieldName(t.t, i)
	f.Anonymous = reflectcore.TypeFieldEmbedded(t.t, i)
	if !isExportedField(f.Name) {
		f.PkgPath = gomodel.ChooseString()
	}
	f.Tag = StructTag(gomodel.ChooseString())
	f.Offset = uintptr(gomodel.ChooseUint64())
	if i < 256 {
		f.Index = staticInts[i : i+1 : i+1]
		gomodel.StartRead(&f.Index[0])
	} else {
		f.Index = []int{i}
	}
	return f
}

// FieldByName returns the struct field with the given name
// and a boolean to indicate if the field was found.
//
// MODEL: structType.FieldByName, inlined. The search of the embedded structs, FieldByNameFunc,
// is not modelled: it decides both which promoted field is found and that none is.
func (t rtype) FieldByName(name string) (f StructField, present bool) {
	if t.Kind() != Struct {
		panic("reflect: FieldByName of non-struct type " + stringFor(t.t))
	}
	// Quick check for top-level name, or struct without embedded fields.
	hasEmbeds := false
	if name != "" {
		for i := 0; i < reflectcore.TypeNumField(t.t); i++ {
			if reflectcore.TypeFieldName(t.t, i) == name {
				return t.Field(i), true
			}
			if reflectcore.TypeFieldEmbedded(t.t, i) {
				hasEmbeds = true
			}
		}
	}
	if !hasEmbeds {
		return
	}
	gomodel.Stuck()
	panic("unreachable")
}
