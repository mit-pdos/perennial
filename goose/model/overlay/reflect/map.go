// Copyright 2024 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package reflect

import "internal/reflectcore"

// Force slow panicking path not inlined, so it won't add to the
// inlining budget of the caller.
// TODO: undo when the inliner is no longer bottom-up only.
//
//go:noinline
func (f flag) panicNotMap() {
	f.mustBe(Map)
}

// mapData is the map v, of type M, as a value of M's underlying type
// map[K]E, in any: the same map.
//
// MODEL: an addition; real reads v.pointer(), the *maps.Map.
func (v Value) mapData() any {
	ptr := v.ptr
	if v.flag&flagIndir != 0 {
		ptr = reflectcore.Load(ptr)
	}
	return reflectcore.ConvertAt(ptr, reflectcore.TypeUnderlying(v.typ()))
}

// MapEntries is the keys and the values of the map v, entry by entry, in the
// order one range over v produces them, each as iter.Key() and iter.Value()
// give it for iter := v.MapRange(). It panics if v's Kind is not [Map].
//
// MODEL: an addition, for internal/fmtsort.Sort: MapRange and MapIter are not
// modelled. The whole range is in this call, so that no code of the caller
// runs between two entries.
func MapEntries(v Value) (keys, values []Value) {
	if v.kind() != Map {
		v.panicNotMap()
	}
	t := v.typ()
	ktype, vtype := reflectcore.TypeKey(t), reflectcore.TypeElem(t)
	ks, es := reflectcore.MapEntries(ktype, vtype, v.mapData())
	kfl := v.flag.ro() | flag(reflectcore.TypeKind(ktype))
	vfl := v.flag.ro() | flag(reflectcore.TypeKind(vtype))
	for i := range ks {
		keys = append(keys, copyVal(ktype, kfl, ks[i]))
		values = append(values, copyVal(vtype, vfl, es[i]))
	}
	return keys, values
}

// copyVal returns a Value containing the map key or value at ptr,
// allocating a new variable as needed.
//
// MODEL: ptr, a pointer-any, points to a new variable (MapEntries), so an
// indirect Value holds ptr itself.
func copyVal(typ any, fl flag, ptr any) Value {
	if !isDirectIface(typ) {
		return Value{typ, ptr, fl | flagIndir}
	}
	return Value{typ, reflectcore.Load(ptr), fl}
}
