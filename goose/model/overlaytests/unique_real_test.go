//go:build !goose

package overlaytests

import (
	"math"
	"runtime"
	"testing"
	"unique"
)

// Go's unique.Make where its model (goose/model/overlay/unique) is stuck, a
// value that == does not find equal to itself: run against the real package
// only (the overlay builds with the tag goose, and gomodel.Stuck blocks in gc).

// A value holding a NaN gets a new handle at every call.
func TestUniqueRealNaN(t *testing.T) {
	nan := math.NaN()
	if unique.Make(nan) == unique.Make(nan) {
		t.Error("Make(NaN) == Make(NaN)")
	}
	type withNaN struct {
		f float64
		s string
	}
	if unique.Make(withNaN{nan, "a"}) == unique.Make(withNaN{nan, "a"}) {
		t.Error("Make(withNaN) == Make(withNaN)")
	}
}

// A value whose == with itself stops at a NaN before an interface holding an
// incomparable dynamic type does not panic comparing, but Make (which hashes
// every field) panics: why the model checks value == value and is stuck when
// it is false, rather than only comparing.
func TestUniqueRealNaNThenUncomparable(t *testing.T) {
	type nanAny struct {
		f float64
		x any
	}
	v := nanAny{math.NaN(), []int{}}
	if v == v {
		t.Fatal("v == v")
	}
	defer func() {
		if _, ok := recover().(runtime.Error); !ok {
			t.Error("Make(nanAny{NaN, []int{}}) did not panic with a runtime.Error")
		}
	}()
	unique.Make(v)
}
