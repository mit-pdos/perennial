package diff

import (
	"crypto/rand"
	"math/big"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// fieldStuck checks that Go gives field i of the struct x points to and that the model is stuck
// on it.
func fieldStuck(t *testing.T, x any, i int) {
	t.Helper()
	g := reflect.ValueOf(x).Elem()
	if o := run(func() any { return g.Field(i) }); o.panicked {
		t.Errorf("Go's Field(%d) of a %v panics", i, g.Type())
	}
	if !stuck(func() { rm.ValueOf(x).Elem().Field(i) }) {
		t.Errorf("the model's Field(%d) (%s) of a %v is not stuck", i, g.Type().Field(i).Name, g.Type())
	}
}

// TestPrivateContents: unexported fields that Go's functions fill and the models do not. Each
// condition holds in Go and fails of what the model leaves in the field (goose/model/overlay/strings,
// sync, runtime; Perennial/TrustedCode/crypto/rand.lean), so the model must not show it.
func TestPrivateContents(t *testing.T) {
	var b strings.Builder
	b.WriteString("x")
	b.Reset()
	if !reflect.ValueOf(&b).Elem().Field(0).IsNil() {
		t.Errorf("Go: Builder.addr is not nil after Reset")
	}
	fieldStuck(t, &b, 0)

	var p sync.Pool
	p.Put(1)
	if reflect.ValueOf(&p).Elem().Field(2).Uint() == 0 {
		t.Errorf("Go: Pool.localSize is 0 after Put")
	}
	fieldStuck(t, &p, 2)

	pcs := make([]uintptr, 10)
	fs := runtime.CallersFrames(pcs[:runtime.Callers(0, pcs)])
	before := reflect.ValueOf(fs).Elem().Field(0).Len()
	fs.Next()
	if reflect.ValueOf(fs).Elem().Field(0).Len() >= before {
		t.Errorf("Go: Frames.callers is no shorter after Next")
	}
	fieldStuck(t, fs, 0)

	// a type of a package without a model, filled by another package's trusted function
	n := big.NewInt(1)
	for i := 0; n.Sign() != 0; i++ {
		var err error
		if n, err = rand.Int(rand.Reader, big.NewInt(2)); err != nil || i > 1000 {
			t.Fatal("rand.Int gives no 0", err)
		}
	}
	if abs := reflect.ValueOf(n).Elem().Field(1); abs.Len() != 0 || abs.IsNil() {
		t.Errorf("Go: abs of a zero rand.Int has length %d, nil: %v", abs.Len(), abs.IsNil())
	}
	fieldStuck(t, n, 0)
	fieldStuck(t, n, 1)
}

type (
	overValue   atomic.Value
	overBuilder strings.Builder
	privInner   struct{ X int }
	PubInner    struct{ X, y int }
	embeds      struct {
		privInner
		PubInner
		sync.Mutex
	}
)

// TestPrivateDerived: the types a program makes of atomic.Value, whose field the model shows, and of
// a type that a model fills are not themselves shown.
func TestPrivateDerived(t *testing.T) {
	var v atomic.Value
	v.Store(1)
	ov := overValue(v) //nolint:govet // a copy
	fieldStuck(t, &ov, 0)
	fieldStuck(t, &overBuilder{}, 0)
	fieldStuck(t, &struct{ v any }{1}, 0)

	// an embedded struct: an exported one is given, and its exported fields; the others are not
	x := embeds{privInner{1}, PubInner{2, 3}, sync.Mutex{}}
	fieldStuck(t, &x, 0)
	m := rm.ValueOf(&x).Elem()
	if got := m.Field(1).Field(0).Int(); got != 2 {
		t.Errorf("the model's x.PubInner.X = %d", got)
	}
	if !stuck(func() { m.Field(1).Field(1) }) {
		t.Errorf("the model gives x.PubInner.y")
	}
	if !stuck(func() { m.Field(2).Field(0) }) {
		t.Errorf("the model gives a field of the embedded x.Mutex")
	}
}

// TestAtomicValueField: the field of an atomic.Value holds what its model
// (Perennial/TrustedCode/sync/atomic.lean) puts there: nil before the first store, then the
// interface last stored, whichever method stored it. The model's reflection shows it.
func TestAtomicValueField(t *testing.T) {
	var v atomic.Value
	check := func(when string, want any) {
		t.Helper()
		g, m := reflect.ValueOf(&v).Elem().Field(0), rm.ValueOf(&v).Elem().Field(0)
		if bits(g) != bits(m) {
			t.Errorf("%s: flags %#x, model %#x", when, bits(g), bits(m))
		}
		if g.NumMethod() != 0 || g.IsNil() != (want == nil) || m.IsNil() != (want == nil) {
			t.Fatalf("%s: Go's field nil: %v, the model's: %v, want the field to be %v", when, g.IsNil(), m.IsNil(), want)
		}
		if want != nil {
			w := reflect.ValueOf(want)
			if g.Elem().Type() != w.Type() || g.Elem().Int() != w.Int() || m.Elem().Int() != w.Int() {
				t.Errorf("%s: Go %v, model %v, want %v", when, g.Elem(), m.Elem().Int(), want)
			}
		}
	}
	check("nothing stored", nil)
	if v.CompareAndSwap(3, 4) {
		t.Error("CompareAndSwap(3, 4) of an empty Value")
	}
	check("a failed CompareAndSwap", nil)
	v.CompareAndSwap(nil, 1)
	check("CompareAndSwap(nil, 1)", 1)
	v.Store(2)
	check("Store(2)", 2)
	v.Swap(3)
	check("Swap(3)", 3)
	v.CompareAndSwap(3, 4)
	check("CompareAndSwap(3, 4)", 4)
	v = atomic.Value{}
	v.Swap(5)
	check("a first Swap(5)", 5)
}
