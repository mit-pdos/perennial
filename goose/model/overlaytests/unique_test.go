package overlaytests

import (
	"math"
	"runtime"
	"sync"
	"testing"
	"unique"
)

// Tests of unique.Make's model (goose/model/overlay/unique) that unique's own
// tests do not make: the properties its MODEL: comment claims of Go's Make,
// which hold of the real package (go test ./...) and of the model (under the
// overlay, etc/model-tests.sh).

type uniqA int
type uniqB int
type uniqStruct struct {
	isV6   bool
	zoneV6 string
}
type uniqZero struct{}

// Handles of equal values are equal, of unequal values unequal, and Value
// returns the value.
func TestUniqueEquality(t *testing.T) {
	vals := []uniqStruct{{}, {isV6: true}, {true, "eth0"}, {true, "eth1"}, {false, "eth0"}}
	hs := make([]unique.Handle[uniqStruct], len(vals))
	for i, v := range vals {
		hs[i] = unique.Make(v)
	}
	for i, v := range vals {
		if hs[i].Value() != v {
			t.Errorf("Make(%v).Value() = %v", v, hs[i].Value())
		}
		// a value built afresh (its string not the same bytes)
		w := uniqStruct{v.isV6, string([]byte(v.zoneV6))}
		if unique.Make(w) != hs[i] {
			t.Errorf("Make(%v) is not the handle of an equal value", w)
		}
		for j := range vals {
			if (hs[i] == hs[j]) != (i == j) {
				t.Errorf("Make(%v) == Make(%v) is %v", vals[i], vals[j], hs[i] == hs[j])
			}
		}
	}
	if unique.Make("a") != unique.Make("a") || unique.Make("a") == unique.Make("b") {
		t.Error("string handles")
	}
}

// Types are kept apart: values of distinct types with the same underlying
// type and value each have their own handle and Value.
func TestUniqueTypes(t *testing.T) {
	a, b := unique.Make(uniqA(1)), unique.Make(uniqB(1))
	if a.Value() != uniqA(1) || b.Value() != uniqB(1) {
		t.Error("Value of uniqA/uniqB")
	}
	if unique.Make(uniqA(1)) != a || unique.Make(uniqB(1)) != b {
		t.Error("handles of uniqA/uniqB")
	}
	// at an interface type, the dynamic type is part of the value
	i1, i2 := unique.Make[any](1), unique.Make[any](int64(1))
	if i1 == i2 {
		t.Error("Make[any](1) == Make[any](int64(1))")
	}
	if unique.Make[any](1) != i1 || i1.Value() != any(1) {
		t.Error("Make[any](1)")
	}
	if unique.Make[any](nil) != unique.Make[any](nil) || unique.Make[any](nil).Value() != nil {
		t.Error("Make[any](nil)")
	}
}

// Values == does not find equal to themselves get a new handle every time;
// values == finds equal (+0 and -0) share one.
func TestUniqueFloat(t *testing.T) {
	nan := math.NaN()
	if unique.Make(nan) == unique.Make(nan) {
		t.Error("Make(NaN) == Make(NaN)")
	}
	if !math.IsNaN(unique.Make(nan).Value()) {
		t.Error("Make(NaN).Value() is not NaN")
	}
	if unique.Make(0.0) != unique.Make(math.Copysign(0, -1)) {
		t.Error("Make(+0) != Make(-0)")
	}
}

// All the values of a zero-size type share one handle.
func TestUniqueZeroSize(t *testing.T) {
	if unique.Make(uniqZero{}) != unique.Make(uniqZero{}) {
		t.Error("zero-size handles differ")
	}
}

// Make panics on a value whose == panics (an interface holding a slice), with
// a runtime error, recoverably: later calls work.
func TestUniquePanic(t *testing.T) {
	for _, v := range []any{[]int{1}, map[int]int{}, func() {}, [1]any{[]int{}}, struct{ x any }{[]int{}}} {
		func() {
			defer func() {
				r := recover()
				if _, ok := r.(runtime.Error); !ok {
					t.Errorf("Make[any](%T): recovered %v, not a runtime.Error", v, r)
				}
			}()
			unique.Make(v)
			t.Errorf("Make[any](%T) did not panic", v)
		}()
	}
	// a struct with an interface field holding a slice, at its own type
	type withAny struct{ x any }
	func() {
		defer func() {
			if _, ok := recover().(runtime.Error); !ok {
				t.Error("Make(withAny{[]int}) did not panic with a runtime.Error")
			}
		}()
		unique.Make(withAny{[]int{}})
	}()
	// later calls work (the model does not hold its mutex after the panic)
	if unique.Make[any](2) != unique.Make[any](2) {
		t.Error("Make after a recovered panic")
	}
}

// Concurrent calls with equal values get one handle; handles survive GCs.
func TestUniqueConcurrent(t *testing.T) {
	const n = 16
	var wg sync.WaitGroup
	hs := make([]unique.Handle[uniqStruct], n)
	for i := range n {
		wg.Add(1)
		go func() {
			defer wg.Done()
			hs[i] = unique.Make(uniqStruct{true, "conc"})
		}()
	}
	wg.Wait()
	runtime.GC()
	runtime.GC()
	for i := range n {
		if hs[i] != hs[0] || unique.Make(uniqStruct{true, "conc"}) != hs[i] {
			t.Fatal("concurrent handles differ")
		}
	}
}
