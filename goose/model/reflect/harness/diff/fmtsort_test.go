package diff

import (
	"reflect"
	"testing"

	model "github.com/mit-pdos/perennial/goose/model/reflect/harness/fmtsortmodel"
	real "github.com/mit-pdos/perennial/goose/model/reflect/harness/fmtsortreal"
	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// Sort must preserve the invalid Value panic and the nil result on non-maps.
// On every map, including a typed nil or empty map, Go returns a non-nil
// slice and the model must be stuck.
func TestFmtSort(t *testing.T) {
	r := newReport(t)
	check := func(name string, g reflect.Value, m rm.Value) {
		t.Helper()
		a := run(func() any { return real.Sort(g) == nil })
		b := run(func() any { return model.Sort(m) == nil })
		if g.Kind() == reflect.Map {
			if a.panicked || a.val != false || !b.stuck {
				t.Errorf("%s: Sort == nil: Go %s, model %s", name, desc(a), desc(b))
			}
			return
		}
		if b.stuck {
			t.Errorf("%s: unexpectedly stuck", name)
			return
		}
		r.cmp(name, a, b)
	}
	check("zero Value", reflect.Value{}, rm.Value{})
	for _, c := range append(values(), e[any]("any(map)", map[string]int{"z": 1, "a": 2})) {
		check(c.name, reflect.ValueOf(c.x), rm.ValueOf(c.x))
		check("&"+c.name, reflect.ValueOf(c.p), rm.ValueOf(c.p))
		check("(&"+c.name+").Elem()", reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem())
	}
	r.finish()
}
