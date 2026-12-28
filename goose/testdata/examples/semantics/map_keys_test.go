package semantics

import (
	"math"
	"testing"
)

func panics(f func() bool) (p, r bool) {
	defer func() { p = recover() != nil }()
	r = f()
	return
}

func TestMapKeyUnhashable(t *testing.T) {
	for name, f := range map[string]func(float64, any) bool{
		"mapKeyInsertArray":      mapKeyInsertArray,
		"mapKeyInsertAnyArray":   mapKeyInsertAnyArray,
		"mapKeyInsertArrayField": mapKeyInsertArrayField,
		"mapKeyInsertStruct":     mapKeyInsertStruct,
		"mapKeyInsertAnyStruct":  mapKeyInsertAnyStruct,
		"mapKeyLookupNil":        mapKeyLookupNil,
		"mapKeyDeleteNil":        mapKeyDeleteNil,
		"mapKeyLookupEmpty":      mapKeyLookupEmpty,
		"mapKeyDeleteEmpty":      mapKeyDeleteEmpty,
	} {
		for _, x := range []float64{math.NaN(), 1} {
			if p, _ := panics(func() bool { return f(x, []int{}) }); !p {
				t.Errorf("%s(%v, []int{}) did not panic", name, x)
			}
			if p, r := panics(func() bool { return f(x, uint64(1)) }); p || !r {
				t.Errorf("%s(%v, 1): panic %v, result %v", name, x, p, r)
			}
		}
	}
	for _, k := range []any{[]int{}, map[int]int{}, func() {}, [0][]int{}, [0]func(){}, cmpList{}} {
		if p, _ := panics(func() bool { return mapKeyInsertAny(k) }); !p {
			t.Errorf("mapKeyInsertAny of a %T did not panic", k)
		}
	}
	for _, k := range []any{nil, math.NaN(), [0]any{}, mapKeyBlank{[]int{}, 1}, new([]int)} {
		if p, r := panics(func() bool { return mapKeyInsertAny(k) }); p || !r {
			t.Errorf("mapKeyInsertAny of a %T: panic %v, result %v", k, p, r)
		}
	}
}
