package diff

import (
	"reflect"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// TestAddr: Value.Addr agrees with Go on every corpus value (unaddressable ValueOf(x) panics,
// zero Value panics, addressable ValueOf(&x).Elem() returns a pointer Value to the same
// variable whose Elem round-trips back to v).
func TestAddr(t *testing.T) {
	r := newReport(t)
	var gz reflect.Value
	var mz rm.Value
	r.cmp("Value{}.Addr", run(func() any { return sumReal(gz.Addr()) }),
		run(func() any { return sumModel(mz.Addr()) }))

	for _, c := range values() {
		x, p := c.x, c.p
		r.cmp("ValueOf("+c.name+").Addr",
			run(func() any { return sumReal(reflect.ValueOf(x).Addr()) }),
			run(func() any { return sumModel(rm.ValueOf(x).Addr()) }))

		gAddr := reflect.ValueOf(p).Elem().Addr()
		mAddr := rm.ValueOf(p).Elem().Addr()
		r.cmp("Addr("+c.name+")",
			run(func() any { return sumReal(gAddr) }),
			run(func() any { return sumModel(mAddr) }))
		r.cmp("Addr("+c.name+").Interface",
			run(func() any { return gAddr.Interface() }),
			run(func() any { return mAddr.Interface() }))
		r.cmp("Addr("+c.name+").UnsafePointer",
			run(func() any { return uintptr(gAddr.UnsafePointer()) }),
			run(func() any { return uintptr(mAddr.UnsafePointer()) }))
		r.cmp("Addr("+c.name+").Elem",
			run(func() any { return sumReal(gAddr.Elem()) }),
			run(func() any { return sumModel(mAddr.Elem()) }))
		r.cmp("Addr("+c.name+").Elem.Interface",
			run(func() any { return gAddr.Elem().Interface() }),
			run(func() any { return mAddr.Elem().Interface() }))
	}

	// Mutation through Addr().Elem() updates the original variable.
	xg, xm := 10, 10
	reflect.ValueOf(&xg).Elem().Addr().Elem().Set(reflect.ValueOf(42))
	rm.ValueOf(&xm).Elem().Addr().Elem().Set(rm.ValueOf(42))
	if xg != 42 || xm != 42 {
		t.Errorf("Addr().Elem().Set: Go %d, model %d", xg, xm)
	}

	r.finish()
	if len(r.stuckOnOK) != 0 {
		t.Errorf("model stuck where Go returns: %v", r.stuckOnOK)
	}
}

type wrapType struct{ rm.Type }

// TestPointerTo: PointerTo and PtrTo agree with Go on every corpus type (including Elem and
// New(t).Type() identity, and nested PointerTo), and are stuck on nil and non-rtype Types
// where Go panics with *reflect.rtype.
func TestPointerTo(t *testing.T) {
	r := newReport(t)
	r.cmp("PointerTo(nil)",
		run(func() any { return reflect.PointerTo(nil) }),
		run(func() any { return realTypeOf(rm.PointerTo(nil)) }))
	r.cmp("PtrTo(nil)",
		run(func() any { return reflect.PtrTo(nil) }),
		run(func() any { return realTypeOf(rm.PtrTo(nil)) }))

	// A non-rtype implementation of Type (struct embedding Type): Go panics, model is stuck.
	w := wrapType{rm.TypeOf(0)}
	if o := run(func() any { return rm.PointerTo(w) }); !o.stuck {
		t.Errorf("PointerTo(wrapType): model %s, not stuck", desc(o))
	}
	if o := run(func() any { return rm.PtrTo(w) }); !o.stuck {
		t.Errorf("PtrTo(wrapType): model %s, not stuck", desc(o))
	}

	for _, ty := range corpusTypes() {
		mt := modelType(ty)
		name := ty.String()
		r.cmp("PointerTo("+name+")",
			run(func() any { return reflect.PointerTo(ty) }),
			run(func() any { return realTypeOf(rm.PointerTo(mt)) }))
		r.cmp("PtrTo("+name+")",
			run(func() any { return reflect.PtrTo(ty) }),
			run(func() any { return realTypeOf(rm.PtrTo(mt)) }))
		r.cmp("PointerTo("+name+").Elem",
			run(func() any { return reflect.PointerTo(ty).Elem() }),
			run(func() any { return realTypeOf(rm.PointerTo(mt).Elem()) }))
		r.cmp("PointerTo(PointerTo("+name+"))",
			run(func() any { return reflect.PointerTo(reflect.PointerTo(ty)) }),
			run(func() any { return realTypeOf(rm.PointerTo(rm.PointerTo(mt))) }))
		if got, want := rm.New(mt).Type(), rm.PointerTo(mt); got != want {
			t.Errorf("New(%s).Type() = %v, want PointerTo = %v", name, realTypeOf(got), realTypeOf(want))
		}
	}

	r.finish()
	if len(r.stuckOnOK) != 0 {
		t.Errorf("model stuck where Go returns: %v", r.stuckOnOK)
	}
}
