package diff

import (
	"fmt"
	"reflect"
	"testing"

	"github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectcore"
	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// bits are the flag bits of a reflect.Value or of a model Value (the same constants), and data is
// its data pointer: real's ptr, and the address the model's ptr holds when flagIndir is set.
func bits(v any) uint64 { return reflect.ValueOf(v).FieldByName("flag").Uint() }

const flagIndir = 1 << 7

func realData(v reflect.Value) uintptr { return reflect.ValueOf(v).FieldByName("ptr").Pointer() }
func modelData(v rm.Value) uintptr {
	return reflect.ValueOf(v).FieldByName("ptr").Elem().Pointer()
}

type inner struct {
	X int
	y string
}
type Inner struct {
	X int
	y string
}
type fieldRec struct {
	A     int
	b     string
	inner // unexported, embedded
	Inner // exported, embedded
	*impl // unexported, embedded pointer
	C     struct {
		D any
		e any
	}
	f           struct{ inner }
	Tag         int `json:"tag"`
	z           [0]int
	_priv, Pub_ bool
	error
	G[int]
	M map[string]int
}
type étage struct{ X int }
type withBlank struct {
	A int
	_ int
	B int
}
type nonASCII struct {
	A int
	é int
	É int
	étage
}
type direct struct{ P *int }
type directZ struct {
	Z struct{}
	P map[string]int
}

// checkFields compares NumField and Field(i), for i out of range too, of two Values meant to be
// the same: the type, every flag bit, the field's address if both are addressable, and
// recursively the fields' fields, elements and Interface. gap names the fields the model is
// stuck on.
func checkFields(r *report, name string, g reflect.Value, m rm.Value, gap func(v reflect.Value, i int) bool) {
	r.cmp(name+".NumField", run(func() any { return g.NumField() }), run(func() any { return m.NumField() }))
	n := 0
	if g.Kind() == reflect.Struct {
		n = g.NumField()
	}
	for i := -1; i <= n; i++ {
		fn := fmt.Sprintf("%s.Field(%d)", name, i)
		gO, mO := run(func() any { return g.Field(i) }), run(func() any { return m.Field(i) })
		if 0 <= i && i < n && gap(g, i) {
			if !mO.stuck || gO.panicked {
				r.t.Errorf("%s: Go %s, model %s, want the model stuck", fn, desc(gO), desc(mO))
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
		r.cmp(fn+".Interface", run(func() any { return gf.Interface() }), run(func() any { return mf.Interface() }))
		if g.CanAddr() && (realData(gf) != modelData(mf) || bits(mf)&flagIndir == 0) {
			r.t.Errorf("%s: address %#x, model %#x", fn, realData(gf), modelData(mf))
		}
		r.cmp(fn+".CanAddr", run(func() any { return gf.CanAddr() }), run(func() any { return mf.CanAddr() }))
		switch gf.Kind() {
		case reflect.Struct:
			checkFields(r, fn, gf, mf, gap)
		case reflect.Interface, reflect.Pointer:
			ge, me := gf.Elem(), mf.Elem()
			r.cmp(fn+".Elem flags", outcome{val: bits(ge)}, outcome{val: bits(me)})
			r.cmp(fn+".Elem", outcome{val: sumReal(ge)}, outcome{val: sumModel(me)})
			if ge.Kind() == reflect.Struct {
				checkFields(r, fn+".Elem", ge, me, gap)
			}
		}
	}
}

// TestField: Value.NumField and Value.Field agree with Go on the type, the flag bits (sticky and
// embedded read-only, addressable, indirect, kind), the address and the contents, on ValueOf(x),
// ValueOf(&x).Elem() and the fields of fields; the panics on a non-struct and an index out of
// range are Go's. The model is stuck on the unexported fields, which Go gives.
func TestField(t *testing.T) {
	r := newReport(t)
	im := impl{}
	x := fieldRec{A: 1, b: "b", inner: inner{2, "y"}, Inner: Inner{3, "z"}, impl: &im,
		f: struct{ inner }{inner{4, "w"}}, Tag: 5, _priv: true, error: fmt.Errorf("e"), G: G[int]{6}}
	x.C.D, x.C.e = Inner{7, "D"}, inner{8, "e"}
	for _, c := range append(values(), e("fieldRec", x), e("zero fieldRec", fieldRec{}),
		e("inner", inner{1, "a"}), e("G", G[string]{"g"}), e("empty", struct{}{})) {
		gap := func(v reflect.Value, i int) bool {
			f := v.Type().Field(i)
			return !f.IsExported() || bits(v)&flagIndir == 0 || reflectcore.LayoutModelled(f.Type)
		}
		checkFields(r, "ValueOf("+c.name+")", reflect.ValueOf(c.x), rm.ValueOf(c.x), gap)
		checkFields(r, "ValueOf(&"+c.name+").Elem()", reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem(), gap)
	}
	checkFields(r, "Value{}", reflect.Value{}, rm.Value{}, func(reflect.Value, int) bool { return false })
	r.finish()
}

// TestFieldStuck: the model is less defined than Go on these fields: a blank one, one whose
// name's first byte is not ASCII, and one of a direct struct (and an unexported one:
// private_test.go). The same direct struct in memory has its exported fields.
func TestFieldStuck(t *testing.T) {
	r := newReport(t)
	at := func(is ...int) func(reflect.Value, int) bool {
		return func(v reflect.Value, i int) bool {
			for _, j := range is {
				if i == j && v.NumField() > 1 {
					return true
				}
			}
			return false
		}
	}
	all := func(reflect.Value, int) bool { return true }
	none := func(reflect.Value, int) bool { return false }
	n := 3
	for _, c := range []struct {
		entry
		val, mem func(reflect.Value, int) bool
	}{
		{e("withBlank", withBlank{A: 1, B: 2}), at(1), at(1)},
		{e("nonASCII", nonASCII{A: 1}), at(1, 2, 3), at(1, 2, 3)},
		{e("direct", direct{&n}), all, none},
		{e("directZ", directZ{P: map[string]int{"a": 1}}), all, none},
	} {
		checkFields(r, "ValueOf("+c.name+")", reflect.ValueOf(c.x), rm.ValueOf(c.x), c.val)
		checkFields(r, "ValueOf(&"+c.name+").Elem()", reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem(), c.mem)
	}
	r.finish()
}

// TestTypeField: Type.Field agrees with Go on the name, the embedded bit, the index and the type,
// exported or not, on the types of the corpus and of its fields, and on the panic for an index out of
// range. The package path (of an unexported field), the tag and the offset are arbitrary in the
// model: only an exported field's empty package path is compared. The model is stuck on
// a name whose first byte is not ASCII, and on a type that is not a struct (Go's panic names the
// type).
func TestTypeField(t *testing.T) {
	r := newReport(t)
	var check func(name string, g reflect.Type, m rm.Type, stuck func(string) bool)
	check = func(name string, g reflect.Type, m rm.Type, stuck func(string) bool) {
		if g.Kind() != reflect.Struct {
			if mO := run(func() any { return m.Field(0) }); !mO.stuck {
				t.Errorf("%s.Field(0): model %s, want it stuck", name, desc(mO))
			}
			return
		}
		if reflectcore.LayoutModelled(g) {
			return
		}
		for i := -1; i <= g.NumField(); i++ {
			fn := fmt.Sprintf("%s.Field(%d)", name, i)
			gO, mO := run(func() any { return g.Field(i) }), run(func() any { return m.Field(i) })
			if gO.panicked {
				r.cmp(fn, gO, mO)
				continue
			}
			gf := gO.val.(reflect.StructField)
			if stuck(gf.Name) {
				if !mO.stuck {
					t.Errorf("%s: model %s, want it stuck", fn, desc(mO))
				}
				continue
			}
			if mO.panicked {
				r.cmp(fn, gO, mO)
				continue
			}
			mf := mO.val.(rm.StructField)
			r.cmp(fn+".Name", outcome{val: gf.Name}, outcome{val: mf.Name})
			r.cmp(fn+".Anonymous", outcome{val: gf.Anonymous}, outcome{val: mf.Anonymous})
			r.cmp(fn+".Index", outcome{val: fmt.Sprint(gf.Index)}, outcome{val: fmt.Sprint(mf.Index)})
			if gf.IsExported() {
				r.cmp(fn+".PkgPath", outcome{val: gf.PkgPath}, outcome{val: mf.PkgPath})
			}
			if want := rm.ValueOf(reflect.Zero(reflect.PointerTo(gf.Type)).Interface()).Type().Elem(); mf.Type != want {
				t.Errorf("%s.Type: not the type of the field, %v", fn, gf.Type)
			}
			if gf.Type.Kind() == reflect.Struct {
				check(fn+".Type", gf.Type, mf.Type, stuck)
			}
		}
	}
	none := func(string) bool { return false }
	for _, c := range append(values(), e("fieldRec", fieldRec{}), e("inner", inner{}),
		e("G", G[string]{}), e("empty", struct{}{}), e("direct", direct{}), e("directZ", directZ{})) {
		if c.x == nil {
			continue
		}
		check("TypeOf("+c.name+")", reflect.TypeOf(c.x), rm.TypeOf(c.x), none)
	}
	odd := func(name string) bool { return name[0] >= 0x80 }
	check("TypeOf(withBlank)", reflect.TypeOf(withBlank{}), rm.TypeOf(withBlank{}), none)
	check("TypeOf(nonASCII)", reflect.TypeOf(nonASCII{}), rm.TypeOf(nonASCII{}), odd)
	r.finish()
}

// manyFields is a struct type of n exported int fields F0, F1, ....
func manyFields(n int) reflect.Type {
	fs := make([]reflect.StructField, n)
	for i := range fs {
		fs[i] = reflect.StructField{Name: fmt.Sprintf("F%d", i), Type: reflect.TypeFor[int]()}
	}
	return reflect.StructOf(fs)
}

// TestTypeFieldIndex: which Index slices of Type.Field share memory, as in Go: those of the same
// index below 256, of one type or of two (read-only memory: not written here), and none at 256 or
// above, where a write to one does not reach the next. Length and capacity are 1.
func TestTypeFieldIndex(t *testing.T) {
	r := newReport(t)
	big := reflect.Zero(manyFields(300)).Interface()
	g1, g2 := reflect.TypeOf(big), reflect.TypeOf(withBlank{})
	m1, m2 := rm.TypeOf(big), rm.TypeOf(withBlank{})
	val := func(v any) outcome { return outcome{val: v} }
	for _, i := range []int{0, 1, 2, 254, 255, 256, 257, 299} {
		name := fmt.Sprintf("Field(%d).Index", i)
		ga, gb := g1.Field(i).Index, g1.Field(i).Index
		ma, mb := m1.Field(i).Index, m1.Field(i).Index
		r.cmp(name+" cap", val(cap(ga)), val(cap(ma)))
		r.cmp(name+" shared", val(&ga[0] == &gb[0]), val(&ma[0] == &mb[0]))
		if i < g2.NumField() {
			r.cmp(name+" shared by two types", val(&ga[0] == &g2.Field(i).Index[0]),
				val(&ma[0] == &m2.Field(i).Index[0]))
		}
		if i >= 256 {
			ga[0], ma[0] = -1, -1
			r.cmp(name+" after a write", val(g1.Field(i).Index[0]), val(m1.Field(i).Index[0]))
		}
	}
	r.finish()
}
