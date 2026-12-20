// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Copy (real: reflect/value.go, go1.26.11 lines 2812-2867), over the slice
// primitives of internal/reflectcore.

package reflect

import (
	"internal/gomodel"
	"internal/reflectcore"
)

// Copy copies the contents of src into dst until either
// dst has been filled or src has been exhausted.
// It returns the number of elements copied.
// Dst and src each must have kind [Slice] or [Array], and
// dst and src must have the same element type.
// It dst is an [Array], it panics if [Value.CanSet] returns false.
//
// As a special case, src can have kind [String] if the element type of dst is kind [Uint8].
//
// MODEL: only a slice dst and a slice src are modelled: an array dst or src
// and a string src (real's stringCopy, for a dst of uint8 elements) are
// stuck, as is real's typesMustMatch panic on different element types (its
// message is built with rtype.String, which the model does not have). Real's
// other panics (a dst or src of another kind, a src or dst obtained through
// an unexported field) are real's. typedslicecopy (a memmove of the first
// min(len(dst), len(src)) elements, the two slices possibly overlapping) is a
// copy of those elements of src into a new slice (MakeSliceAt), then from it
// into dst, element by element (SliceIndex, Load, Store, as Set stores): the
// same final contents of dst as the memmove's, also when the slices overlap.
// Both slice headers are read once, before the copy, as real reads them, so
// a copy that overwrites the variable holding dst's own slice (dst an element
// of itself) still writes into the slice dst held when Copy was called.
// A concurrent access to dst or src during the copy races in Go as in the
// model.
func Copy(dst, src Value) int {
	dk := dst.kind()
	if dk != Array && dk != Slice {
		panic(&ValueError{"reflect.Copy", dk})
	}
	if dk == Array {
		gomodel.Stuck()
	}
	dst.mustBeExported()

	sk := src.kind()
	if sk != Array && sk != Slice {
		if sk == String && Kind(reflectcore.TypeKind(reflectcore.TypeElem(dst.typ()))) == Uint8 {
			gomodel.Stuck()
		}
		panic(&ValueError{"reflect.Copy", sk})
	}
	if sk == Array {
		gomodel.Stuck()
	}
	src.mustBeExported()

	de := reflectcore.TypeElem(dst.typ())
	if de != reflectcore.TypeElem(src.typ()) {
		gomodel.Stuck()
	}

	// real reads each slice header once (ds = *(*unsafeheader.Slice)(dst.ptr)):
	// a snapshot of each slice, boxed, so that a store into dst's elements
	// that overwrites dst's own slice variable does not move the copy
	ds := reflectcore.Box(reflectcore.Load(dst.slicePtr()))
	ss := reflectcore.Box(reflectcore.Load(src.slicePtr()))
	n := reflectcore.SliceLen(de, ds)
	if m := reflectcore.SliceLen(de, ss); m < n {
		n = m
	}
	tmp := reflectcore.Box(reflectcore.MakeSliceAt(de, n, n))
	for i := 0; i < n; i++ {
		reflectcore.Store(reflectcore.SliceIndex(de, tmp, i), reflectcore.Load(reflectcore.SliceIndex(de, ss, i)))
	}
	for i := 0; i < n; i++ {
		reflectcore.Store(reflectcore.SliceIndex(de, ds, i), reflectcore.Load(reflectcore.SliceIndex(de, tmp, i)))
	}
	return n
}
