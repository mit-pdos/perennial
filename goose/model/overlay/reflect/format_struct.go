// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Struct access in reflect/value.go, go1.26.11 lines 1262-1304 and 1953-1959.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// MODEL: Field checks the kind and bounds as in Go. For an in-range field,
// reflectcore lacks the export and embedding bits needed for flagRO
// and a way to address the field within the original struct.
func (v Value) Field(i int) Value {
	if v.kind() != Struct {
		panic(&ValueError{"reflect.Value.Field", v.kind()})
	}
	if uint(i) >= uint(reflectcore.TypeNumField(v.typ())) {
		panic("reflect: Field index out of range")
	}
	gomodel.Stuck()
	panic("unreachable")
}

// MODEL: NumField uses the same kind check and TypeNumField for len(tt.Fields).
func (v Value) NumField() int {
	v.mustBe(Struct)
	return reflectcore.TypeNumField(v.typ())
}
