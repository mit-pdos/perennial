// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Struct fields of a type, from reflect/type.go, go1.26.11 lines 772-778,
// 1080-1110 and 1183-1222.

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

// MODEL: structType.Field, inlined. The field's tag, its offset and the package
// path of an unexported name are arbitrary: reflectcore has no primitive for
// them. (stringFor is names-only, so the first panic is not reached.) Index is
// read-only: for i < 256, Go's is in read-only data.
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
	f.Index = []int{i}
	gomodel.StartRead(&f.Index[0])
	return f
}
