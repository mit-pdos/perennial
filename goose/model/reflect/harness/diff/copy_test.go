package diff

import (
	"errors"
	"fmt"
	"reflect"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// TestCopy: the model's Copy (goose/model/overlay/reflect/copy.go) agrees with Go's on slices:
// the count returned and dst's contents after, for lengths 0..4 of dst and src, element types
// int, string, a struct, an interface (with nil elements) and a pointer, named slice types, and
// overlapping slices of one backing array (dst after src, src after dst, the same). Where Go
// panics (a non-slice kind, an unexported-field Value) the model panics alike or is stuck; on
// what it does not model (an array, a string src, different element types) it is stuck. The
// stuck/panic classification is run()'s.
func TestCopy(t *testing.T) {
	type pt struct {
		A int
		b string
	}
	type myInts []int
	mk := func(n int) []int {
		s := make([]int, n)
		for i := range s {
			s[i] = 10*n + i
		}
		return s
	}
	// the cases the model does not model, where Go returns: required stuck
	stuckByDesign := map[string]bool{"string src": true, "array src": true}
	// one case: build fresh dst/src for each side, copy, compare count and dst's contents
	check := func(name string, build func() (dst, src any)) {
		gd, gs := build()
		md, ms := build()
		gO := run(func() any { return reflect.Copy(reflect.ValueOf(gd), reflect.ValueOf(gs)) })
		mO := run(func() any { return rm.Copy(rm.ValueOf(md), rm.ValueOf(ms)) })
		switch {
		case mO.stuck && stuckByDesign[name]:
		case stuckByDesign[name]:
			t.Errorf("%s: model %s, not stuck", name, desc(mO))
		case mO.stuck && !gO.panicked:
			t.Errorf("%s: model stuck, Go returns %v", name, gO.val)
		case mO.stuck:
		case gO.panicked != mO.panicked:
			t.Errorf("%s: Go %s, model %s", name, desc(gO), desc(mO))
		case gO.panicked:
			if gO.pv != mO.pv {
				t.Errorf("%s: Go panics %q, model %q", name, gO.pv, mO.pv)
			}
		default:
			if gO.val != mO.val || !reflect.DeepEqual(gd, md) {
				t.Errorf("%s: Go %v %v, model %v %v", name, gO.val, gd, mO.val, md)
			}
		}
	}
	for dn := 0; dn <= 4; dn++ {
		for sn := 0; sn <= 4; sn++ {
			dn, sn := dn, sn
			check(fmt.Sprintf("[]int %d<-%d", dn, sn), func() (any, any) { return mk(dn), mk(sn) })
			check(fmt.Sprintf("myInts %d<-%d", dn, sn), func() (any, any) { return myInts(mk(dn)), myInts(mk(sn)) })
			check(fmt.Sprintf("[]string %d<-%d", dn, sn), func() (any, any) {
				d, s := make([]string, dn), make([]string, sn)
				for i := range s {
					s[i] = fmt.Sprint("s", i)
				}
				return d, s
			})
			check(fmt.Sprintf("[]pt %d<-%d", dn, sn), func() (any, any) {
				d, s := make([]pt, dn), make([]pt, sn)
				for i := range s {
					s[i] = pt{i, "x"}
				}
				return d, s
			})
			check(fmt.Sprintf("[]error %d<-%d", dn, sn), func() (any, any) {
				d, s := make([]error, dn), make([]error, sn)
				for i := range d {
					d[i] = errors.New("old")
				}
				for i := range s {
					if i%2 == 0 {
						s[i] = errors.New("e")
					}
				}
				return d, s
			})
			check(fmt.Sprintf("[]*int %d<-%d", dn, sn), func() (any, any) {
				d, s := make([]*int, dn), make([]*int, sn)
				for i := range s {
					s[i] = &[]int{i}[0]
				}
				return d, s
			})
		}
	}
	// overlapping slices of one backing array: dst's contents compared through the backing array
	for off := -3; off <= 3; off++ {
		for n := 0; n <= 5; n++ {
			off, n := off, n
			name := fmt.Sprintf("overlap off %d n %d", off, n)
			build := func() (base []int, dst, src []int) {
				base = mk(12)
				d0, s0 := 4, 4+off
				return base, base[d0 : d0+n], base[s0 : s0+n]
			}
			gb, gd, gs := build()
			mb, md, ms := build()
			gc := reflect.Copy(reflect.ValueOf(gd), reflect.ValueOf(gs))
			mc := rm.Copy(rm.ValueOf(md), rm.ValueOf(ms))
			if gc != mc || !reflect.DeepEqual(gb, mb) {
				t.Errorf("%s: Go %d %v, model %d %v", name, gc, gb, mc, mb)
			}
		}
	}
	// dst an element of itself: real reads dst's header once, so overwriting
	// the variable that holds dst's slice does not move the copy
	{
		type S []S
		run2 := func(cp func(outer S, x, y S) int) (S, S, S, int) {
			x, y := make(S, 2), make(S, 2)
			outer := make(S, 2)
			outer[0] = outer
			n := cp(outer, x, y)
			return outer, x, y, n
		}
		gOut, gx, _, gn := run2(func(outer S, x, y S) int {
			return reflect.Copy(reflect.ValueOf(outer).Index(0), reflect.ValueOf(S{x, y}))
		})
		mOut, mx, _, mn := run2(func(outer S, x, y S) int {
			return rm.Copy(rm.ValueOf(outer).Index(0), rm.ValueOf(S{x, y}))
		})
		gShape := [3]bool{gOut[1] != nil, gx[1] != nil, gn == 2}
		mShape := [3]bool{mOut[1] != nil, mx[1] != nil, mn == 2}
		if gShape != mShape {
			t.Errorf("self-overwriting dst: Go (outer[1] set, x[1] set, n==2) %v, model %v", gShape, mShape)
		}
		if !gShape[0] || gShape[1] {
			t.Errorf("self-overwriting dst: Go's behavior changed: %v", gShape)
		}
	}
	{
		type T struct {
			X []T
			N int
		}
		build := func() (T, []T) {
			outer := T{X: make([]T, 3), N: 0}
			outer.X[0] = T{X: outer.X, N: 7}
			return outer, []T{{N: 1}, {N: 2}, {N: 3}}
		}
		gO, gs := build()
		mO, ms := build()
		gn := reflect.Copy(reflect.ValueOf(gO.X), reflect.ValueOf(gs))
		mn := rm.Copy(rm.ValueOf(mO.X), rm.ValueOf(ms))
		ns := func(o T) []int {
			r := []int{}
			for _, e := range o.X {
				r = append(r, e.N)
			}
			return r
		}
		if gn != mn || fmt.Sprint(ns(gO)) != fmt.Sprint(ns(mO)) {
			t.Errorf("struct with self slice: Go %d %v, model %d %v", gn, ns(gO), mn, ns(mO))
		}
	}
	// panics and the unmodelled cases
	check("dst int", func() (any, any) { return 1, []int{1} })
	check("src int", func() (any, any) { return []int{1}, 2 })
	check("src map", func() (any, any) { return []int{1}, map[int]int{} })
	check("elem mismatch", func() (any, any) { return []int{1}, []int64{2} })
	check("array dst", func() (any, any) { return [2]int{}, []int{1} })
	check("string src", func() (any, any) { return []byte{0, 0}, "ab" })
	if o := run(func() any { return rm.Copy(rm.ValueOf(new([2]int)).Elem(), rm.ValueOf([]int{1})) }); !o.stuck {
		t.Errorf("addressable array dst: model %s, not stuck", desc(o))
	}
	if n := reflect.Copy(reflect.ValueOf(new([2]int)).Elem(), reflect.ValueOf([]int{1})); n != 1 {
		t.Errorf("addressable array dst: Go %d", n)
	}
	check("array src", func() (any, any) { return []int{0, 0}, [2]int{1, 2} })
	check("string src, []int dst", func() (any, any) { return []int{0}, "ab" })
	// a Value obtained through an unexported field: mustBeExported's panic
	type hid struct{ s []int }
	h1, h2 := hid{[]int{1, 2}}, hid{[]int{1, 2}}
	gO := run(func() any { return reflect.Copy(reflect.ValueOf(h1).Field(0), reflect.ValueOf([]int{3})) })
	if !gO.panicked {
		t.Errorf("unexported dst: Go does not panic")
	}
	_ = h2 // the model has no Value.Field (stuck): nothing to compare
}
