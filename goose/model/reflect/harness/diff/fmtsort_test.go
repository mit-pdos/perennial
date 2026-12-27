package diff

import (
	"fmt"
	"math"
	"os"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"sync/atomic"
	"testing"

	fmtmodel "github.com/mit-pdos/perennial/goose/model/reflect/harness/fmtmodel"
	model "github.com/mit-pdos/perennial/goose/model/reflect/harness/fmtsortmodel"
	real "github.com/mit-pdos/perennial/goose/model/reflect/harness/fmtsortreal"
	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// describeReal and describeModel give a Value's type, flag bits and contents in one form: the
// contents are those of the variable it holds (an interface's dynamic value).
func describeReal(v reflect.Value) string {
	return fmt.Sprintf("%v %#x %#v", v.Type(), bits(v), v)
}

func describeModel(v rm.Value) string {
	data := reflect.ValueOf(v).FieldByName("ptr").Elem()
	if bits(v)&flagIndir != 0 {
		data = data.Elem()
	}
	return fmt.Sprintf("%v %#x %#v", realTypeOf(v.Type()), bits(v), data)
}

type hidden struct{ M any }

type strKey string

func (strKey) String() string { return "STRINGER" }

type structKey struct {
	S string
	N int
}

type privKey struct {
	S string
	n int
}

// held is an atomic.Value that holds x: its unexported field, an interface, is one the model gives.
func held(x any) *atomic.Value {
	v := new(atomic.Value)
	if x != nil {
		v.Store(x)
	}
	return v
}

type blankKey struct {
	_ int
	A int
}

type ptrKey struct {
	N int
	P *int
}

func maps() []entry {
	nan := math.NaN()
	big := map[int]string{}
	for i := range 50 {
		big[(i*37)%101-50] = fmt.Sprint(i)
	}
	return []entry{
		e("strings", map[string]bool{"b": false, "a": true, "": true}), e("one", map[string]int{"a": 1}),
		e("strKey", map[strKey]bool{"k": true, "j": false}), e("ints", big),
		e("int8", map[int8]int{-1: 1, 3: 2, -128: 3}), e("uint", map[uint64]int{1 << 63: 1, 2: 2}),
		e("bool", map[bool]string{true: "t", false: "f"}),
		e("floats", map[float64]int{1.5: 1, -2: 2, math.Inf(1): 3, nan: 4, math.Inf(-1): 5}),
		e("structs", map[structKey][]int{{"a", 2}: {1}, {"a", 1}: nil, {"", 9}: {2}}),
		e("struct{}", map[struct{}]int{{}: 1}), e("ptr elems", map[string]*int{"b": nil, "a": new(int)}),
		e("map elems", map[int]map[string]int{2: nil, 1: {"x": 1}}), e("any elems", map[int]any{1: nil, 2: "s", 3: 4}),
		e("nil any key", map[any]int{nil: 1, "a": 2}), e("one any key", map[any]error{"a": nil}),
		e("one ptr", map[*int]int{nil: 1}), e("one array", map[[2]int]int{{1, 2}: 3}),
		e("nil", map[string]int(nil)), e("empty", map[string]int{}), e("myMap", myMap{"z": 1, "y": 2}),
	}
}

// pairs are the ways the tests make the Value of an entry: ValueOf(x), ValueOf(&x).Elem(), and
// x in an exported field of type any and in an atomic.Value, whose field is unexported (read-only).
func pairs(c entry) map[string]struct {
	g reflect.Value
	m rm.Value
} {
	exp, unexp := hidden{c.x}, held(c.x)
	return map[string]struct {
		g reflect.Value
		m rm.Value
	}{
		c.name:                      {reflect.ValueOf(c.x), rm.ValueOf(c.x)},
		"(&" + c.name + ").Elem()":  {reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem()},
		"hidden{" + c.name + "}":    {reflect.ValueOf(exp).Field(0).Elem(), rm.ValueOf(exp).Field(0).Elem()},
		"held(" + c.name + ")":      {reflect.ValueOf(*unexp).Field(0).Elem(), rm.ValueOf(*unexp).Field(0).Elem()},
		"(&held(" + c.name + ")).v": {reflect.ValueOf(unexp).Elem().Field(0).Elem(), rm.ValueOf(unexp).Elem().Field(0).Elem()},
	}
}

// TestMapEntries: Value.Len on maps is Go's, and reflect.MapEntries, an addition of the model,
// gives the Values that MapRange's iter.Key() and iter.Value() give: the types, flag bits (the
// read-only ones among them) and contents of the same entries, in some order; on another kind
// Go's MapRange panics and the model is stuck in valueMethodName.
func TestMapEntries(t *testing.T) {
	r := newReport(t)
	for _, c := range append(values(), maps()...) {
		for name, p := range pairs(c) {
			if p.g.Kind() == reflect.Map {
				r.cmp(name+".Len", run(func() any { return p.g.Len() }), run(func() any { return p.m.Len() }))
			}
			gO := run(func() any {
				var es []string
				for it := p.g.MapRange(); it.Next(); {
					es = append(es, describeReal(it.Key())+" -> "+describeReal(it.Value()))
				}
				sort.Strings(es)
				return es
			})
			mO := run(func() any {
				var es []string
				ks, vs := rm.MapEntries(p.m)
				for i := range ks {
					es = append(es, describeModel(ks[i])+" -> "+describeModel(vs[i]))
				}
				sort.Strings(es)
				return es
			})
			r.cmp(name+".MapEntries", gO, mO)
		}
	}
	// the entries are copies: a write to the map after the range does not reach them
	m := map[string][2]int{"a": {1, 2}}
	ks, vs := rm.MapEntries(rm.ValueOf(m))
	m["a"] = [2]int{3, 4}
	if got := vs[0].Interface(); len(ks) != 1 || got != [2]int{1, 2} {
		t.Errorf("MapEntries after a write: %v", got)
	}
	r.finish()
}

// TestFmtSort: Sort gives Go's entries, in Go's order, on maps, and Go's nil result and panic
// elsewhere. The model is stuck on the maps of two entries or more where two keys compared are both
// pointers, non-nil channels, complex numbers, arrays or non-nil interface values, or are structs
// that reach such a field, an unexported or a blank one, or any field if the struct is held directly.
func TestFmtSort(t *testing.T) {
	r := newReport(t)
	gaps := map[string]bool{}
	n, ch := 1, make(chan int)
	gap := func(x entry) entry {
		gaps[x.name] = true
		return x
	}
	stuckMaps := []entry{
		gap(e("ptrs", map[*int]int{nil: 1, &n: 2})), gap(e("chans", map[chan int]int{ch: 1, make(chan int): 2})),
		gap(e("complex", map[complex128]int{1: 1, 2i: 2})), gap(e("arrays", map[[2]int]int{{1, 2}: 1, {1, 3}: 2})),
		gap(e("anys", map[any]int{1: 1, "a": 2})),
		gap(e("blanks", map[blankKey]int{{A: 1}: 1, {A: 2}: 2})),
		gap(e("directs", map[direct]int{{&n}: 1, {nil}: 2})),
		gap(e("struct ptrs", map[ptrKey]int{{1, &n}: 1, {1, nil}: 2})),
		gap(e("private", map[privKey]int{{"a", 1}: 1, {"a", 2}: 2})),
		// not stuck: nil sorts first, and the first fields decide
		e("private apart", map[privKey]int{{"a", 1}: 1, {"b", 2}: 2}),
		e("nil chan", map[chan int]int{nil: 1, ch: 2}), e("nil any", map[any]int{nil: 1, 3: 2}),
		e("struct ptrs apart", map[ptrKey]int{{1, &n}: 1, {2, nil}: 2}),
		e("one blank", map[blankKey]int{{A: 1}: 1}), e("one direct", map[direct]int{{&n}: 1}),
	}
	for _, c := range append(append(values(), maps()...), stuckMaps...) {
		for name, p := range pairs(c) {
			gO := run(func() any {
				s := real.Sort(p.g)
				if s == nil {
					return nil
				}
				es := []string{}
				for _, kv := range s {
					es = append(es, describeReal(kv.Key)+" -> "+describeReal(kv.Value))
				}
				return es
			})
			mO := run(func() any {
				s := model.Sort(p.m)
				if s == nil {
					return nil
				}
				es := []string{}
				for _, kv := range s {
					es = append(es, describeModel(kv.Key)+" -> "+describeModel(kv.Value))
				}
				return es
			})
			if gaps[c.name] {
				if !mO.stuck || gO.panicked {
					t.Errorf("Sort(%s): Go %s, model %s, want the model stuck", name, desc(gO), desc(mO))
				}
				continue
			}
			r.cmp("Sort("+name+")", gO, mO)
		}
	}
	r.cmp("Sort(Value{})", run(func() any { return real.Sort(reflect.Value{}) == nil }), run(func() any { return model.Sort(rm.Value{}) == nil }))
	r.finish()
}

// TestPrintMapsStructs: Go's own printer, over the models of reflect and fmtsort, prints structs
// and maps with %v as over the real ones: what fmt.Sprintf("%v", v) gives for an atomic.Value v
// that holds a map, and the rest of the corpus. The model is stuck where Go prints an address or a
// type's name, on an element of an array, and on the gaps of TestField and TestFmtSort.
func TestPrintMapsStructs(t *testing.T) {
	m := map[string]bool{"b": false, "a": true}
	mk := map[strKey]bool{"k": true}
	for _, c := range []struct {
		x    any
		want string
	}{
		{*held(m), "{map[a:true b:false]}"}, {held(m), "&{map[a:true b:false]}"},
		{*held(nil), "{<nil>}"}, {*held(map[string]bool{}), "{map[]}"},
		{*held(map[string]bool(nil)), "{map[]}"}, {*held(mk), "{map[k:true]}"},
		{mk, "map[STRINGER:true]"}, {hidden{mk}, "{map[STRINGER:true]}"},
		{map[structKey][]int{{"b", 1}: {1, 2}, {"a", 2}: nil}, "map[{a 2}:[] {b 1}:[1 2]]"},
	} {
		if g := fmt.Sprintf("%v", c.x); g != c.want {
			t.Errorf("Go prints %#v as %q, want %q", c.x, g, c.want)
		}
		o := run(func() any { return fmtmodel.Sprintf("%v", c.x) })
		if o.panicked || o.val != c.want {
			t.Errorf("%#v: model %s, want %q", c.x, desc(o), c.want)
		}
	}
	n, nstuck := 0, 0
	for _, c := range append(values(), maps()...) {
		for _, x := range []any{c.x, hidden{c.x}, *held(c.x)} {
			for _, verb := range []string{"%v", "%d", "%s", "%+v", "%#v"} {
				g := fmt.Sprintf(verb, x)
				o := run(func() any { return fmtmodel.Sprintf(verb, x) })
				n++
				switch {
				case o.stuck, !o.panicked && strings.Contains(o.val.(string), "PANIC"):
					// fmt catches a panic of a method it calls, the harness's stuck among them
					nstuck++
					if verb == "%v" && reflect.TypeOf(c.x).Kind() == reflect.Map && c.name != "one array" {
						t.Errorf("%s of %s: stuck", verb, c.name)
					}
				case o.panicked || o.val != g:
					t.Errorf("%s of %T %s: Go %q, model %s", verb, x, c.name, g, desc(o))
				}
			}
		}
	}
	t.Logf("%d prints, %d stuck", n, nstuck)
}

// TestCompareText: the model's compare is Go's text but for three arms, which are gomodel.Stuck there.
func TestCompareText(t *testing.T) {
	body := func(file string) string {
		b, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		f := regexp.MustCompile(`(?ms)^func compare\(.*?^}$`).FindString(string(b))
		if f == "" {
			t.Fatalf("no compare in %s", file)
		}
		return f
	}
	want, stuck := body("../fmtsortreal/sort.go"), "\t\tgomodel.Stuck()\n\t\tpanic(\"unreachable\")\n"
	for _, arm := range []struct {
		text string
		n    int
	}{
		// complex numbers
		{"\t\ta, b := aVal.Complex(), bVal.Complex()\n" +
			"\t\tif c := cmp.Compare(real(a), real(b)); c != 0 {\n\t\t\treturn c\n\t\t}\n" +
			"\t\treturn cmp.Compare(imag(a), imag(b))\n", 1},
		// pointers, and channels
		{"\t\treturn cmp.Compare(aVal.Pointer(), bVal.Pointer())\n", 2},
	} {
		if n := strings.Count(want, arm.text); n != arm.n {
			t.Fatalf("Go's compare has %d times, not %d:\n%s", n, arm.n, arm.text)
		}
		want = strings.ReplaceAll(want, arm.text, stuck)
	}
	if got := body("../../../overlay/internal/fmtsort/sort.go"); got != want {
		t.Errorf("the model's compare is not Go's with three arms stuck:\n%s\nwant:\n%s", got, want)
	}
}
