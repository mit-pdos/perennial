package diff

import (
	"reflect"
	"testing"
	"unsafe"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// TestGetters: Value.UnsafePointer (goose/model/overlay/reflect/getters.go) agrees with Go on
// every corpus value, on ValueOf(x) and on the addressable ValueOf(&x).Elem(): results and
// panics; CanInt, Int, CanUint and Uint are stuck (unmodelled, by design) on all of them.
// UnsafePointer's result is compared as a uintptr (the same address: the harness's ConvertAt
// converts with the real reflect). The model is stuck,
// by design, on UnsafePointer of the kinds it does not model (Chan, Map, Func, Slice, String),
// where Go returns: the test requires it stuck there, and agreeing everywhere else. As
// (*fmt.pp).fmtPointer calls it, also on a ValueOf of named pointer types.
func TestGetters(t *testing.T) {
	r := newReport(t)
	type myU8 uint8
	type myI64 int64
	type myUptr uintptr
	n := 7
	extra := []entry{
		e("myU8", myU8(200)), e("myI64", myI64(-9)), e("myUptr", myUptr(13)),
		e("min int64", int64(-1<<63)), e("max uint64", ^uint64(0)), e("min int8", int8(-128)),
	}
	unmodelled := map[reflect.Kind]bool{reflect.Chan: true, reflect.Map: true, reflect.Func: true,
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
			for name, f := range map[string]func() any{
				"CanInt": func() any { return m.CanInt() }, "Int": func() any { return m.Int() },
				"CanUint": func() any { return m.CanUint() }, "Uint": func() any { return m.Uint() },
			} {
				if o := run(f); !o.stuck {
					t.Errorf("%s.%s: model %s, not stuck", pr.name, name, desc(o))
				}
			}
			gO := run(func() any { return uintptr(g.UnsafePointer()) })
			mO := run(func() any { return uintptr(m.UnsafePointer()) })
			if g.IsValid() && unmodelled[g.Kind()] {
				if !mO.stuck {
					t.Errorf("%s.UnsafePointer: kind %v: model %s, not stuck", pr.name, g.Kind(), desc(mO))
				}
				continue
			}
			r.cmp(pr.name+".UnsafePointer", gO, mO)
		}
	}
	// the pointer itself, through a named pointer type and an unsafe.Pointer
	if a, b := uintptr(reflect.ValueOf(myPtr(&n)).UnsafePointer()), uintptr(rm.ValueOf(myPtr(&n)).UnsafePointer()); a != b || b != uintptr(unsafe.Pointer(&n)) {
		t.Errorf("UnsafePointer(myPtr(&n)): Go %#x, model %#x, &n %#x", a, b, uintptr(unsafe.Pointer(&n)))
	}
	r.finish()
	if len(r.stuckOnOK) != 0 {
		t.Errorf("model stuck where Go returns: %v", r.stuckOnOK)
	}
}
