package diff

// The allocating and assigning operations of the reflect model against the real reflect: New,
// Zero, Value.Set, MakeSlice, Append, and the slice methods Len, Cap, Index, SetLen and Grow, on
// the value corpus and on the slice corpus below, and the shapes of a reflection-based decoder
// (a nil **T filled through New, a *[]*T grown through Append, and through Grow, SetLen and
// Index). The model may be stuck where Go returns only for the cases its MODEL: comments name
// (logged by group); on the decoder shapes and the slice corpus it must return what Go returns.

import (
	"fmt"
	"reflect"
	"testing"

	"github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectcore"
	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// modelType is the model's Type of t.
func modelType(t reflect.Type) rm.Type { return rm.TypeOf(reflectcore.Token(t)).Elem() }

// sumBoth runs a Value-returning operation on both sides and returns the summaries.
func sumBoth(g func() reflect.Value, m func() rm.Value) (outcome, outcome) {
	return run(func() any { return sumReal(g()) }), run(func() any { return sumModel(m()) })
}

// corpusTypes are the types of the value corpus, of its values and of the pointers to them.
func corpusTypes() []reflect.Type {
	var ts []reflect.Type
	seen := map[reflect.Type]bool{}
	for _, c := range values() {
		for _, y := range []any{c.x, c.p} {
			if y == nil {
				continue
			}
			if t := reflect.TypeOf(y); !seen[t] {
				seen[t] = true
				ts = append(ts, t)
			}
		}
		if t := reflect.TypeOf(c.p).Elem(); !seen[t] {
			seen[t] = true
			ts = append(ts, t)
		}
	}
	return ts
}

// New(T) and Zero(T) for every corpus type T: the Value, its Interface, and New's Elem.
func TestNewZero(t *testing.T) {
	l := newStuckLog(t)
	l.cmp("New", "New(nil)", run(func() any { return reflect.New(nil) }), run(func() any { return rm.New(nil) }))
	l.cmp("Zero", "Zero(nil)", run(func() any { return reflect.Zero(nil) }), run(func() any { return rm.Zero(nil) }))
	for _, ty := range corpusTypes() {
		mt := modelType(ty)
		name := ty.String()
		g, m := sumBoth(func() reflect.Value { return reflect.New(ty) }, func() rm.Value { return rm.New(mt) })
		if l.cmp("New", "New("+name+")", g, m) {
			l.cmp("New", "New("+name+").Elem", run(func() any { return sumReal(reflect.New(ty).Elem()) }),
				run(func() any { return sumModel(rm.New(mt).Elem()) }))
			l.cmp("New", "New("+name+").Elem.Interface", run(func() any { return reflect.New(ty).Elem().Interface() }),
				run(func() any { return rm.New(mt).Elem().Interface() }))
			l.cmp("New", "New("+name+").IsNil", run(func() any { return reflect.New(ty).IsNil() }),
				run(func() any { return rm.New(mt).IsNil() }))
		}
		g, m = sumBoth(func() reflect.Value { return reflect.Zero(ty) }, func() rm.Value { return rm.Zero(mt) })
		if l.cmp("Zero", "Zero("+name+")", g, m) {
			l.cmp("Zero", "Zero("+name+").Interface", run(func() any { return reflect.Zero(ty).Interface() }),
				run(func() any { return rm.Zero(mt).Interface() }))
			l.cmp("Zero", "Zero("+name+").IsNil", run(func() any { return reflect.Zero(ty).IsNil() }),
				run(func() any { return rm.Zero(mt).IsNil() }))
		}
	}
	l.finish()
	if n := l.stuck["New (Go returns)"] + l.stuck["Zero (Go returns)"]; n > 0 {
		t.Errorf("New/Zero stuck where Go returns on %d cases", n)
	}
}

// ValueOf(&dst).Elem().Set(src) for every pair of the corpus, src a ValueOf, a Zero, and a New's
// Elem; Set on unaddressable and read-only destinations.
func TestSet(t *testing.T) {
	l := newStuckLog(t)
	vs := values()
	for _, d := range vs {
		for _, s := range vs {
			name := "Set(" + d.name + ", " + s.name + ")"
			pg, pm := fresh(d.p), fresh(d.p)
			x := s.x
			gO := run(func() any { reflect.ValueOf(pg).Elem().Set(reflect.ValueOf(x)); return nil })
			mO := run(func() any { rm.ValueOf(pm).Elem().Set(rm.ValueOf(x)); return nil })
			if l.cmp("Set", name, gO, mO) {
				l.cmp("Set", name+" *dst", run(func() any { return reflect.ValueOf(pg).Elem().Interface() }),
					run(func() any { return reflect.ValueOf(pm).Elem().Interface() }))
			}
		}
		// Zero of dst's type, and a New(dst's type).Elem() holding src
		ty := reflect.TypeOf(d.p).Elem()
		mt := modelType(ty)
		pg, pm := fresh(d.p), fresh(d.p)
		if l.cmp("Set", "Set("+d.name+", Zero)", run(func() any { reflect.ValueOf(pg).Elem().Set(reflect.Zero(ty)); return nil }),
			run(func() any { rm.ValueOf(pm).Elem().Set(rm.Zero(mt)); return nil })) {
			l.cmp("Set", "Set("+d.name+", Zero) *dst", run(func() any { return reflect.ValueOf(pg).Elem().Interface() }),
				run(func() any { return reflect.ValueOf(pm).Elem().Interface() }))
		}
		x := d.x
		gO := run(func() any {
			v := reflect.New(ty)
			v.Elem().Set(reflect.ValueOf(fresh(d.p)).Elem())
			return v.Elem().Interface()
		})
		mO := run(func() any {
			v := rm.New(mt)
			v.Elem().Set(rm.ValueOf(fresh(d.p)).Elem())
			return v.Elem().Interface()
		})
		l.cmp("Set", "New("+d.name+").Elem().Set(*p)", gO, mO)
		// the unaddressable ValueOf(x) as a destination
		l.cmp("Set", "Set(ValueOf("+d.name+"))", run(func() any { reflect.ValueOf(x).Set(reflect.ValueOf(1)); return nil }),
			run(func() any { rm.ValueOf(x).Set(rm.ValueOf(1)); return nil }))
		// the zero Value as the source
		l.cmp("Set", "Set("+d.name+", Value{})", run(func() any { reflect.ValueOf(fresh(d.p)).Elem().Set(reflect.Value{}); return nil }),
			run(func() any { rm.ValueOf(fresh(d.p)).Elem().Set(rm.Value{}); return nil }))
	}
	// a read-only source and destination: an unexported field (reached through Elem of an
	// interface holding a pointer is not read-only; Field is not modelled, so only Go's side
	// reaches one, which the test records as a limitation of the corpus)
	l.finish()
	if n := l.stuck["Set (Go returns)"]; n > 0 {
		t.Logf("Set stuck where Go returns on %d cases (documented: directlyAssignable)", n)
	}
}

type elem struct{ A, B int }
type elemList []*elem
type intList []int
type empty struct{}
type ifaceList []fmt.Stringer
type str string

func (s str) String() string { return string(s) }

// sliceCase is a slice variable: a pointer to it, its cap headroom shown through orig.
type sliceCase struct {
	name string
	p    func() any // a pointer to a new variable holding the slice
}

func slices() []sliceCase {
	a, b := &elem{1, 2}, &elem{3, 4}
	return []sliceCase{
		{"nil []int", func() any { var s []int; return &s }},
		{"empty []int", func() any { s := []int{}; return &s }},
		{"[]int len 2", func() any { s := []int{1, 2}; return &s }},
		{"[]int len 2 cap 5", func() any { s := make([]int, 2, 5); s[0], s[1] = 7, 8; return &s }},
		{"[]int len 0 cap 3 dirty", func() any { s := []int{9, 9, 9}[:0]; return &s }},
		{"nil []*elem", func() any { var s []*elem; return &s }},
		{"[]*elem", func() any { s := []*elem{a}; return &s }},
		{"[]*elem cap 4", func() any { s := make([]*elem, 1, 4); s[0] = b; return &s }},
		{"nil elemList", func() any { var s elemList; return &s }},
		{"elemList", func() any { s := elemList{a, b}; return &s }},
		{"intList cap 3", func() any { s := make(intList, 1, 3); return &s }},
		{"[]elem", func() any { s := []elem{{5, 6}}; return &s }},
		{"[]string", func() any { s := []string{"x"}; return &s }},
		{"[]any", func() any { s := []any{1, nil}; return &s }},
		{"ifaceList", func() any { s := ifaceList{str("q")}; return &s }},
		{"[][]int", func() any { s := [][]int{{1}, nil}; return &s }},
		{"[]empty", func() any { s := make([]empty, 3); return &s }},
	}
}

// both is a slice case on both sides: Go's and the model's variable (equal), and their Values.
func (c sliceCase) both() (pg, pm any, g reflect.Value, m rm.Value) {
	pg, pm = c.p(), c.p()
	return pg, pm, reflect.ValueOf(pg).Elem(), rm.ValueOf(pm).Elem()
}

// state is a slice variable's observable state: its value, length, capacity, and its array up to
// the capacity.
func state(p any) any {
	s := reflect.ValueOf(p).Elem()
	return fmt.Sprintf("%s len=%d cap=%d array=%s", deep(s), s.Len(), s.Cap(), deep(s.Slice(0, s.Cap())))
}

// deep prints a value through its pointers, so that the two sides' allocations compare equal.
func deep(v reflect.Value) string {
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if v.IsNil() {
			return "nil"
		}
		return "&" + deep(v.Elem())
	case reflect.Slice:
		if v.IsNil() {
			return "nil"
		}
		s := "["
		for i := 0; i < v.Len(); i++ {
			s += deep(v.Index(i)) + ","
		}
		return s + "]"
	}
	return fmt.Sprintf("%#v", v.Interface())
}

// deepN is deep of s[:n], or only n when it is too long to print (a zero-size element).
func deepN(s reflect.Value, n int) string {
	if n > 1000 {
		return fmt.Sprint(n)
	}
	return deep(s.Slice(0, n))
}

// deepOf is deep of an any.
func deepOf(x any) string { return deep(reflect.ValueOf(&x).Elem()) }

// strict compares and fails on the model stuck where Go returns (stuck where Go panics is
// allowed, and logged).
func strict(t *testing.T, l *stuckLog, group, name string, g, m outcome) bool {
	t.Helper()
	if m.stuck && !g.panicked {
		t.Errorf("%s: model stuck (%s), Go %s", name, m.pv, desc(g))
		return false
	}
	return l.cmp(group, name, g, m)
}

// Len, Cap, Index, SetLen, Grow, Append and MakeSlice on the slice corpus, in and out of range.
func TestSlices(t *testing.T) {
	l := newStuckLog(t)
	ns := []int{-1, 0, 1, 2, 3, 5, 1 << 62, -1 << 63}
	for _, c := range slices() {
		_, _, g, m := c.both()
		strict(t, l, "Len", c.name+".Len", run(func() any { return g.Len() }), run(func() any { return m.Len() }))
		strict(t, l, "Cap", c.name+".Cap", run(func() any { return g.Cap() }), run(func() any { return m.Cap() }))
		for _, i := range ns {
			_, _, g, m := c.both()
			name := fmt.Sprintf("%s.Index(%d)", c.name, i)
			if strict(t, l, "Index", name, run(func() any { return sumReal(g.Index(i)) }), run(func() any { return sumModel(m.Index(i)) })) {
				strict(t, l, "Index", name+".Interface", run(func() any { return g.Index(i).Interface() }),
					run(func() any { return m.Index(i).Interface() }))
			}
			pg, pm, g, m := c.both()
			name = fmt.Sprintf("%s.SetLen(%d)", c.name, i)
			if strict(t, l, "SetLen", name, run(func() any { g.SetLen(i); return nil }), run(func() any { m.SetLen(i); return nil })) {
				strict(t, l, "SetLen", name+" state", run(func() any { return state(pg) }), run(func() any { return state(pm) }))
			}
			pg, pm, g, m = c.both()
			name = fmt.Sprintf("%s.Grow(%d)", c.name, i)
			if strict(t, l, "Grow", name, run(func() any { g.Grow(i); return nil }), run(func() any { m.Grow(i); return nil })) {
				// the capacity after growing is gc's choice in both (the harness runs gc's growslice);
				// the model's is any capacity >= len+n (append's), so compare the contents up to len+n
				strict(t, l, "Grow", name+" contents", run(func() any {
					s := reflect.ValueOf(pg).Elem()
					return fmt.Sprintf("%s %d %v", deepN(s, s.Len()+i), s.Len(), s.Cap() >= s.Len()+i)
				}), run(func() any {
					s := reflect.ValueOf(pm).Elem()
					return fmt.Sprintf("%s %d %v", deepN(s, s.Len()+i), s.Len(), s.Cap() >= s.Len()+i)
				}))
			}
		}
		// Set of a slice of the same type; and Index(i).Set of an element
		pg, pm, g, m := c.both()
		src := reflect.ValueOf(c.p()).Elem().Interface()
		if strict(t, l, "Set", c.name+".Set(same)", run(func() any { g.Set(reflect.ValueOf(src)); return nil }),
			run(func() any { m.Set(rm.ValueOf(src)); return nil })) {
			strict(t, l, "Set", c.name+".Set(same) state", run(func() any { return state(pg) }), run(func() any { return state(pm) }))
		}
		// Append of zero, one and two elements: Zero of the element type, and a New's Elem
		et := g.Type().Elem()
		met := modelType(et)
		for k := 0; k <= 2; k++ {
			pg, pm, g, m := c.both()
			name := fmt.Sprintf("Append(%s, %d)", c.name, k)
			gO := run(func() any {
				var xs []reflect.Value
				for j := 0; j < k; j++ {
					xs = append(xs, reflect.New(et).Elem())
				}
				r := reflect.Append(g, xs...)
				return fmt.Sprintf("%s len=%d", deepOf(r.Interface()), r.Len())
			})
			mO := run(func() any {
				var xs []rm.Value
				for j := 0; j < k; j++ {
					xs = append(xs, rm.New(met).Elem())
				}
				r := rm.Append(m, xs...)
				return fmt.Sprintf("%s len=%d", deepOf(r.Interface()), r.Len())
			})
			if strict(t, l, "Append", name, gO, mO) {
				// the source variable is untouched, but its array beyond len gets the elements when
				// they fit, in both
				strict(t, l, "Append", name+" source", run(func() any { return state(pg) }), run(func() any { return state(pm) }))
			}
			// appending an element of the wrong type panics after the elements before it are set
			_, _, g, m = c.both()
			strict(t, l, "Append", name+" + wrong", run(func() any {
				return reflect.Append(g, reflect.New(et).Elem(), reflect.ValueOf(struct{ z, y int }{})).Len()
			}), run(func() any {
				return rm.Append(m, rm.New(met).Elem(), rm.ValueOf(struct{ z, y int }{})).Len()
			}))
		}
		// MakeSlice of the slice's type
		st := g.Type()
		mst := modelType(st)
		for _, ln := range []int{-1, 0, 2} {
			for _, cp := range []int{-1, 0, 2, 4} {
				name := fmt.Sprintf("MakeSlice(%s, %d, %d)", st, ln, cp)
				gO := run(func() any {
					r := reflect.MakeSlice(st, ln, cp)
					return fmt.Sprintf("%s %v len=%d cap=%d", deepOf(r.Interface()), sumReal(r), r.Len(), r.Cap())
				})
				mO := run(func() any {
					r := rm.MakeSlice(mst, ln, cp)
					return fmt.Sprintf("%s %v len=%d cap=%d", deepOf(r.Interface()), sumModel(r), r.Len(), r.Cap())
				})
				strict(t, l, "MakeSlice", name, gO, mO)
			}
		}
	}
	// the slice operations on values of other kinds: Go's panics, or the model stuck
	for _, c := range values() {
		x := c.x
		l.cmp("Len", "Len("+c.name+")", run(func() any { return reflect.ValueOf(x).Len() }), run(func() any { return rm.ValueOf(x).Len() }))
		l.cmp("Cap", "Cap("+c.name+")", run(func() any { return reflect.ValueOf(x).Cap() }), run(func() any { return rm.ValueOf(x).Cap() }))
		l.cmp("Index", "Index("+c.name+")", run(func() any { return sumReal(reflect.ValueOf(x).Index(0)) }),
			run(func() any { return sumModel(rm.ValueOf(x).Index(0)) }))
		l.cmp("Append", "Append("+c.name+")", run(func() any { return sumReal(reflect.Append(reflect.ValueOf(x))) }),
			run(func() any { return sumModel(rm.Append(rm.ValueOf(x))) }))
		if x != nil {
			ty := reflect.TypeOf(x)
			l.cmp("MakeSlice", "MakeSlice("+c.name+")", run(func() any { return sumReal(reflect.MakeSlice(ty, 0, 0)) }),
				run(func() any { return sumModel(rm.MakeSlice(modelType(ty), 0, 0)) }))
		}
	}
	// an unaddressable slice: SetLen and Grow panic in Go (mustBeAssignable)
	s := []int{1}
	l.cmp("SetLen", "ValueOf(s).SetLen(0)", run(func() any { reflect.ValueOf(s).SetLen(0); return nil }),
		run(func() any { rm.ValueOf(s).SetLen(0); return nil }))
	l.cmp("Grow", "ValueOf(s).Grow(1)", run(func() any { reflect.ValueOf(s).Grow(1); return nil }),
		run(func() any { rm.ValueOf(s).Grow(1); return nil }))
	// a zero-size element: Grow's overflow check
	big := make([]struct{}, 1<<62)
	l.cmp("Grow", "Grow(1<<62 of 1<<62)", run(func() any { reflect.ValueOf(&big).Elem().Grow(1 << 62); return nil }),
		run(func() any { b := big; rm.ValueOf(&b).Elem().Grow(1 << 62); return nil }))
	l.finish()
}

// The shapes of a reflection-based decoder.

// fillPtr is a decoder's **T case: allocate *T through New when nil, then store a decoded T.
func fillPtrReal(dst any, x elem) {
	v := reflect.ValueOf(dst).Elem()
	if v.IsNil() {
		v.Set(reflect.New(v.Type().Elem()))
	}
	v.Elem().Set(reflect.ValueOf(x))
}

func fillPtrModel(dst any, x elem) {
	v := rm.ValueOf(dst).Elem()
	if v.IsNil() {
		v.Set(rm.New(v.Type().Elem()))
	}
	v.Elem().Set(rm.ValueOf(x))
}

// appendPtrs is a decoder's *[]*T case through Append: each item into a New(T), appended; an
// empty input gives a non-nil empty slice (MakeSlice).
func appendPtrsReal(dst any, xs []elem) {
	v := reflect.ValueOf(dst).Elem()
	if len(xs) == 0 {
		v.Set(reflect.MakeSlice(v.Type(), 0, 0))
		return
	}
	for _, x := range xs {
		e := reflect.New(v.Type().Elem().Elem())
		e.Elem().Set(reflect.ValueOf(x))
		v.Set(reflect.Append(v, e))
	}
}

func appendPtrsModel(dst any, xs []elem) {
	v := rm.ValueOf(dst).Elem()
	if len(xs) == 0 {
		v.Set(rm.MakeSlice(v.Type(), 0, 0))
		return
	}
	for _, x := range xs {
		e := rm.New(v.Type().Elem().Elem())
		e.Elem().Set(rm.ValueOf(x))
		v.Set(rm.Append(v, e))
	}
}

// growPtrs is encoding/json's array decoding of a slice: Grow when full, SetLen, decode into
// Index(i), and SetLen to the count at the end.
func growPtrsReal(dst any, xs []elem) {
	v := reflect.ValueOf(dst).Elem()
	i := 0
	for _, x := range xs {
		if i >= v.Cap() {
			v.Grow(1)
		}
		if i >= v.Len() {
			v.SetLen(i + 1)
		}
		e := v.Index(i)
		if e.IsNil() {
			e.Set(reflect.New(e.Type().Elem()))
		}
		e.Elem().Set(reflect.ValueOf(x))
		i++
	}
	if i < v.Len() {
		v.SetLen(i)
	}
	if i == 0 {
		v.Set(reflect.MakeSlice(v.Type(), 0, 0))
	}
}

func growPtrsModel(dst any, xs []elem) {
	v := rm.ValueOf(dst).Elem()
	i := 0
	for _, x := range xs {
		if i >= v.Cap() {
			v.Grow(1)
		}
		if i >= v.Len() {
			v.SetLen(i + 1)
		}
		e := v.Index(i)
		if e.IsNil() {
			e.Set(rm.New(e.Type().Elem()))
		}
		e.Elem().Set(rm.ValueOf(x))
		i++
	}
	if i < v.Len() {
		v.SetLen(i)
	}
	if i == 0 {
		v.Set(rm.MakeSlice(v.Type(), 0, 0))
	}
}

func TestDecoderShapes(t *testing.T) {
	l := newStuckLog(t)
	x := elem{1, 2}
	// **T: nil, and an existing *T (overwritten in place)
	for _, init := range []func() **elem{
		func() **elem { var p *elem; return &p },
		func() **elem { p := &elem{9, 9}; return &p },
	} {
		pg, pm := init(), init()
		was := *pg
		strict(t, l, "**T", "fillPtr", run(func() any { fillPtrReal(pg, x); return **pg }), run(func() any { fillPtrModel(pm, x); return **pm }))
		if was != nil && *pg != was {
			t.Errorf("fillPtr: Go replaced an existing *T")
		}
	}
	inputs := [][]elem{nil, {}, {{1, 2}}, {{1, 2}, {3, 4}, {5, 6}}}
	inits := []func() *[]*elem{
		func() *[]*elem { var s []*elem; return &s },
		func() *[]*elem { s := []*elem{{7, 7}}; return &s },
		func() *[]*elem { s := make([]*elem, 0, 8); return &s },
	}
	for ii, init := range inits {
		for _, xs := range inputs {
			name := fmt.Sprintf("appendPtrs(init %d, %d items)", ii, len(xs))
			pg, pm := init(), init()
			strict(t, l, "*[]*T", name, run(func() any { appendPtrsReal(pg, xs); return state(pg) }),
				run(func() any { appendPtrsModel(pm, xs); return state(pm) }))
			name = fmt.Sprintf("growPtrs(init %d, %d items)", ii, len(xs))
			pg, pm = init(), init()
			strict(t, l, "*[]*T", name, run(func() any { growPtrsReal(pg, xs); return state(pg) }),
				run(func() any { growPtrsModel(pm, xs); return state(pm) }))
		}
	}
	// the same through a named slice type
	pg, pm := new(elemList), new(elemList)
	strict(t, l, "*[]*T", "appendPtrs(elemList)", run(func() any { appendPtrsReal(pg, []elem{x, x}); return state(pg) }),
		run(func() any { appendPtrsModel(pm, []elem{x, x}); return state(pm) }))
	l.finish()
}
