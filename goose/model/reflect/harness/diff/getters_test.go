package diff

import (
	"reflect"
	"testing"
	"unsafe"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// TestGetters: Value.{Bool, CanInt, Int, CanUint, Uint, String, UnsafePointer}
// (goose/model/overlay/reflect/getters.go) agree with Go on every corpus value, on
// ValueOf(x), on the addressable ValueOf(&x).Elem(), and on the zero Value: results and
// panics. UnsafePointer's result is compared as a uintptr (the same address: the harness's
// ConvertAt converts with the real reflect). The model is stuck, by design, on UnsafePointer
// of the kinds it does not model (Chan, Map, Func, Slice, String) and on String of valid
// non-String kinds (which call unmodelled rtype.String), where Go returns: the test requires
// it stuck there, and agreeing everywhere else. As (*fmt.pp).fmtPointer calls it, also on a
// ValueOf of named pointer types.
func TestGetters(t *testing.T) {
	r := newReport(t)
	type myBool bool
	type myU8 uint8
	type myI64 int64
	type myUptr uintptr
	type myStr string
	n := 7
	extra := []entry{
		e("true", true), e("false", false), e("myBool(true)", myBool(true)), e("myBool(false)", myBool(false)),
		e("myU8", myU8(200)), e("myI64", myI64(-9)), e("myUptr", myUptr(13)),
		e("min int64", int64(-1<<63)), e("max uint64", ^uint64(0)), e("min int8", int8(-128)),
		e("myStr", myStr("uid-123")), e("empty myStr", myStr("")),
	}
	unmodelledPtr := map[reflect.Kind]bool{reflect.Chan: true, reflect.Map: true, reflect.Func: true,
		reflect.Slice: true, reflect.String: true}
	for _, c := range append(values(), extra...) {
		x, p := c.x, c.p
		pairs := []struct {
			name string
			g    func() reflect.Value
			m    func() rm.Value
		}{
			{"ValueOf(" + c.name + ")", func() reflect.Value { return reflect.ValueOf(x) }, func() rm.Value { return rm.ValueOf(x) }},
			{"ValueOf(&" + c.name + ").Elem()", func() reflect.Value { return reflect.ValueOf(p).Elem() }, func() rm.Value { return rm.ValueOf(p).Elem() }},
		}
		for _, pr := range pairs {
			g, m := pr.g(), pr.m()
			r.cmp(pr.name+".Bool", run(func() any { return g.Bool() }), run(func() any { return m.Bool() }))
			r.cmp(pr.name+".CanInt", run(func() any { return g.CanInt() }), run(func() any { return m.CanInt() }))
			r.cmp(pr.name+".Int", run(func() any { return g.Int() }), run(func() any { return m.Int() }))
			r.cmp(pr.name+".CanUint", run(func() any { return g.CanUint() }), run(func() any { return m.CanUint() }))
			r.cmp(pr.name+".Uint", run(func() any { return g.Uint() }), run(func() any { return m.Uint() }))

			gStr := run(func() any { return g.String() })
			mStr := run(func() any { return m.String() })
			if g.IsValid() && g.Kind() != reflect.String {
				if !mStr.stuck {
					t.Errorf("%s.String: kind %v: model %s, not stuck", pr.name, g.Kind(), desc(mStr))
				}
			} else {
				r.cmp(pr.name+".String", gStr, mStr)
			}

			gO := run(func() any { return uintptr(g.UnsafePointer()) })
			mO := run(func() any { return uintptr(m.UnsafePointer()) })
			if g.IsValid() && unmodelledPtr[g.Kind()] {
				if !mO.stuck {
					t.Errorf("%s.UnsafePointer: kind %v: model %s, not stuck", pr.name, g.Kind(), desc(mO))
				}
				continue
			}
			r.cmp(pr.name+".UnsafePointer", gO, mO)
		}
	}
	// zero Value
	var gz reflect.Value
	var mz rm.Value
	r.cmp("Value{}.Bool", run(func() any { return gz.Bool() }), run(func() any { return mz.Bool() }))
	r.cmp("Value{}.CanInt", run(func() any { return gz.CanInt() }), run(func() any { return mz.CanInt() }))
	r.cmp("Value{}.Int", run(func() any { return gz.Int() }), run(func() any { return mz.Int() }))
	r.cmp("Value{}.CanUint", run(func() any { return gz.CanUint() }), run(func() any { return mz.CanUint() }))
	r.cmp("Value{}.Uint", run(func() any { return gz.Uint() }), run(func() any { return mz.Uint() }))
	r.cmp("Value{}.String", run(func() any { return gz.String() }), run(func() any { return mz.String() }))
	// the pointer itself, through a named pointer type and an unsafe.Pointer
	if a, b := uintptr(reflect.ValueOf(myPtr(&n)).UnsafePointer()), uintptr(rm.ValueOf(myPtr(&n)).UnsafePointer()); a != b || b != uintptr(unsafe.Pointer(&n)) {
		t.Errorf("UnsafePointer(myPtr(&n)): Go %#x, model %#x, &n %#x", a, b, uintptr(unsafe.Pointer(&n)))
	}
	r.finish()
	if len(r.stuckOnOK) != 0 {
		t.Errorf("model stuck where Go returns: %v", r.stuckOnOK)
	}
}
