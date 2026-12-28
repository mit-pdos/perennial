package diff

import (
	"fmt"
	"reflect"
	"testing"

	"github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectcore"
	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

type Deep struct{ X, Z, D int }
type Left struct {
	X, L, Both int
	Deep
}
type Right struct{ X, R, Both int }

// a direct field X after the embedded structs that have one; Both is ambiguous
type shadow struct {
	Left
	*Right
	X    string
	priv int
	Any  any
}

// a direct field X before them
type shadowFirst struct {
	X    string
	Priv int
	Left
	*Right
}
type embedIface struct {
	error
	A int
}
type embedUnexported struct {
	inner
	A int
}
type flat struct {
	A, B int
	priv string
	_    int
	S    []int
	In   Inner
}

var fieldNames = []string{"A", "B", "X", "Y", "Z", "D", "L", "R", "Both", "priv", "Priv", "Any", "S", "In", "y",
	"Left", "Right", "Deep", "inner", "Inner", "error", "Error", "G", "P", "_", "", "a", "Missing", "é"}

func fieldByNameCorpus() []entry {
	n := 3
	return []entry{
		e("shadow", shadow{Left: Left{X: 1, Deep: Deep{Z: 2}}, Right: &Right{X: 3, R: 4}, X: "x", priv: 5, Any: 6}),
		e("shadow, nil embedded pointer", shadow{X: "x"}),
		e("shadowFirst", shadowFirst{X: "x", Right: &Right{R: 4}}),
		e("shadowFirst, nil embedded pointer", shadowFirst{X: "x"}),
		e("embedIface", embedIface{fmt.Errorf("e"), 1}),
		e("embedUnexported", embedUnexported{inner{1, "y"}, 2}),
		e("fieldRec", fieldRec{A: 1, b: "b"}),
		e("flat", flat{A: 1, B: 2, priv: "p", S: []int{3}, In: Inner{4, "y"}}),
		e("empty", struct{}{}),
		e("nonASCII", nonASCII{A: 1}),
		e("direct", direct{&n}),
		e("int", 7), e("string", "s"), e("pointer", &flat{A: 1}), e("slice", []flat{{A: 1}}),
	}
}

// direct is the index of the first field of t with this name, or -1; embeds is whether t has an
// embedded field.
func directField(t reflect.Type, name string) (direct int, embeds bool) {
	direct = -1
	for i := 0; i < t.NumField(); i++ {
		if direct < 0 && t.Field(i).Name == name && name != "" {
			direct = i
		}
		embeds = embeds || t.Field(i).Anonymous
	}
	return direct, embeds
}

// TestFieldByName: Value.FieldByName agrees with Go on a direct field (its type, every flag bit, its
// address, its contents and Interface), whether or not it shadows a promoted one; on a missing
// name in a struct with no embedded field and on "" (the zero Value). The model is stuck, whatever Go answers, on every
// other name of a struct with an embedded field, where Field is (TestField, TestFieldStuck), and on
// a Value that is not a struct, on which Go panics.
func TestFieldByName(t *testing.T) {
	r := newReport(t)
	stuckOn := map[string]int{}
	check := func(name, field string, g reflect.Value, m rm.Value) {
		fn := fmt.Sprintf("%s.FieldByName(%q)", name, field)
		gO, mO := run(func() any { return g.FieldByName(field) }), run(func() any { return m.FieldByName(field) })
		if g.Kind() != reflect.Struct {
			// the model's mustBe is stuck where Go's panics
			if !gO.panicked || !mO.stuck {
				t.Errorf("%s: Go %s, model %s, want a panic and stuck", fn, desc(gO), desc(mO))
			}
			return
		}
		why := ""
		i, embeds := directField(g.Type(), field)
		switch {
		case i < 0 && embeds && field != "":
			why = "search of embedded fields: Go panics"
			if !gO.panicked {
				why = "search of embedded fields: Go finds one"
				if !gO.val.(reflect.Value).IsValid() {
					why = "search of embedded fields: Go finds none"
				}
			}
		case i >= 0:
			if run(func() any { return m.Field(i) }).stuck {
				why = "Field is stuck"
			}
		}
		if why != "" {
			stuckOn[why]++
			if !mO.stuck {
				t.Errorf("%s: model %s, want it stuck (%s)", fn, desc(mO), why)
			}
			return
		}
		if gO.panicked || mO.panicked {
			r.cmp(fn, gO, mO)
			return
		}
		gf, mf := gO.val.(reflect.Value), mO.val.(rm.Value)
		if gf.IsValid() != (i >= 0) {
			t.Errorf("%s: Go's IsValid is %v", fn, gf.IsValid())
		}
		r.cmp(fn+" flags", outcome{val: bits(gf)}, outcome{val: bits(mf)})
		r.cmp(fn, outcome{val: sumReal(gf)}, outcome{val: sumModel(mf)})
		r.cmp(fn+".Interface", run(func() any { return gf.Interface() }), run(func() any { return mf.Interface() }))
		r.cmp(fn+".CanSet", run(func() any { return gf.CanSet() }), run(func() any { return mf.CanSet() }))
		if gf.IsValid() && g.CanAddr() && realData(gf) != modelData(mf) {
			t.Errorf("%s: address %#x, model %#x", fn, realData(gf), modelData(mf))
		}
	}
	for _, c := range fieldByNameCorpus() {
		for _, f := range fieldNames {
			check("ValueOf("+c.name+")", f, reflect.ValueOf(c.x), rm.ValueOf(c.x))
			check("ValueOf(&"+c.name+").Elem()", f, reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem())
		}
	}
	for _, f := range fieldNames {
		check("Value{}", f, reflect.Value{}, rm.Value{})
	}
	for _, w := range []string{"search of embedded fields: Go finds one", "search of embedded fields: Go finds none", "Field is stuck"} {
		if stuckOn[w] == 0 {
			t.Errorf("no case of: %s", w)
		}
	}
	t.Logf("stuck: %v", stuckOn)
	r.finish()
}

// TestFieldByNameSet: a write through the field that FieldByName gives is Go's.
func TestFieldByNameSet(t *testing.T) {
	g, m := shadow{Right: &Right{}}, shadow{Right: &Right{}}
	reflect.ValueOf(&g).Elem().FieldByName("X").Set(reflect.ValueOf("new"))
	rm.ValueOf(&m).Elem().FieldByName("X").Set(rm.ValueOf("new"))
	if g.X != "new" || m.X != "new" || g.Left != m.Left || *g.Right != *m.Right {
		t.Errorf("Go %+v, model %+v", g, m)
	}
}

// TestTypeFieldByName: Type.FieldByName agrees with Go on the field and on whether there is one, where
// TestFieldByName's does; a direct unexported field too, which the type gives.
func TestTypeFieldByName(t *testing.T) {
	r := newReport(t)
	for _, c := range fieldByNameCorpus() {
		g, m := reflect.TypeOf(c.x), rm.TypeOf(c.x)
		for _, f := range fieldNames {
			fn := fmt.Sprintf("TypeOf(%s).FieldByName(%q)", c.name, f)
			call := func() (any, bool) { return m.FieldByName(f) }
			mO := run(func() any { mf, ok := call(); return [2]any{mf, ok} })
			if g.Kind() != reflect.Struct {
				if !mO.panicked {
					t.Errorf("%s: model %s, want a panic", fn, desc(mO))
				}
				continue
			}
			i, embeds := directField(g, f)
			if i < 0 && embeds && f != "" || i >= 0 && g.Field(i).Name[0] >= 0x80 {
				if !mO.stuck {
					t.Errorf("%s: model %s, want it stuck", fn, desc(mO))
				}
				continue
			}
			gf, gok := g.FieldByName(f)
			if mO.panicked {
				t.Errorf("%s: model %s", fn, desc(mO))
				continue
			}
			got := mO.val.([2]any)
			mf := got[0].(rm.StructField)
			r.cmp(fn+" ok", outcome{val: gok}, outcome{val: got[1]})
			r.cmp(fn+".Name", outcome{val: gf.Name}, outcome{val: mf.Name})
			r.cmp(fn+".Anonymous", outcome{val: gf.Anonymous}, outcome{val: mf.Anonymous})
			r.cmp(fn+".Index", outcome{val: fmt.Sprint(gf.Index)}, outcome{val: fmt.Sprint(mf.Index)})
		}
	}
	r.finish()
}

// TestFieldByIndex: Value.FieldByIndex agrees with Go on paths of every length: through an embedded
// struct and an embedded pointer, and on the panics on a nil one, a path through a field that is not a
// struct, and an index out of range.
func TestFieldByIndex(t *testing.T) {
	r := newReport(t)
	paths := [][]int{nil, {}, {0}, {1}, {2}, {9}, {-1}, {0, 0}, {0, 3}, {0, 3, 1}, {1, 0}, {1, 1}, {1, 7}, {2, 0}, {0, 3, 9}, {0, 0, 0}, {5, 0}}
	for _, c := range fieldByNameCorpus() {
		for _, p := range paths {
			for _, a := range []struct {
				name string
				g    reflect.Value
				m    rm.Value
			}{{"ValueOf(" + c.name + ")", reflect.ValueOf(c.x), rm.ValueOf(c.x)},
				{"ValueOf(&" + c.name + ").Elem()", reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem()}} {
				fn := fmt.Sprintf("%s.FieldByIndex(%v)", a.name, p)
				gO, mO := run(func() any { return a.g.FieldByIndex(p) }), run(func() any { return a.m.FieldByIndex(p) })
				if mO.stuck && !gO.panicked {
					// only where Field is: an unexported, blank or direct field, or a non-ASCII name
					if steps := stuckSteps(a.g, p); !steps {
						t.Errorf("%s: model stuck, Go %s", fn, desc(gO))
					}
					continue
				}
				if gO.panicked || mO.panicked {
					r.cmp(fn, gO, mO)
					continue
				}
				gf, mf := gO.val.(reflect.Value), mO.val.(rm.Value)
				r.cmp(fn+" flags", outcome{val: bits(gf)}, outcome{val: bits(mf)})
				r.cmp(fn, outcome{val: sumReal(gf)}, outcome{val: sumModel(mf)})
			}
		}
	}
	r.finish()
}

// stuckSteps is whether some step of the path is a field Field is stuck on.
func stuckSteps(v reflect.Value, path []int) bool {
	for _, i := range path {
		if v.Kind() == reflect.Pointer {
			v = v.Elem()
		}
		f := v.Type().Field(i)
		if !f.IsExported() || f.Name[0] >= 0x80 || bits(v)&flagIndir == 0 || reflectcore.LayoutModelled(f.Type) {
			return true
		}
		v = v.Field(i)
	}
	return false
}
