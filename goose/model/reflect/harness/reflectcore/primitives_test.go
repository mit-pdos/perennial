package reflectcore

// Per-primitive tests: each stub of core_harness.go (a case of the reflection extension,
// Perennial/GooseLang/Ext/Reflect/Impl.lean, written over the real reflect) against the static Go
// operation the rule claims it is, over the corpus of corpus_test.go; and each stuck point of a
// rule where real Go panics, or where the rule is less defined than Go.

import (
	"math"
	"reflect"
	"testing"
	"unsafe"
)

// FuncResolveAt's shapes give the type arguments that a Go compiler would infer from the
// dynamic type.
func TestShapeArgs(t *testing.T) {
	ty := reflect.TypeFor[int]()
	cases := []struct {
		s    Shape
		d    reflect.Type
		want []reflect.Type // nil: stuck
	}{
		{Self, reflect.TypeFor[myInt](), []reflect.Type{reflect.TypeFor[myInt]()}},
		{Shape{Kind: ShapeSlice}, reflect.TypeFor[mySlice](), []reflect.Type{reflect.TypeFor[mySlice](), ty}},
		{Shape{Kind: ShapeSlice}, reflect.TypeFor[[]string](), []reflect.Type{reflect.TypeFor[[]string](), reflect.TypeFor[string]()}},
		{Shape{Kind: ShapeSlice}, reflect.TypeFor[[3]int](), nil},
		{Shape{Kind: ShapeMap}, reflect.TypeFor[myMap](), []reflect.Type{reflect.TypeFor[myMap](), reflect.TypeFor[string](), ty}},
		{Shape{Kind: ShapeMap}, ty, nil},
		{Shape{Kind: ShapePtr}, reflect.TypeFor[myPtr](), []reflect.Type{reflect.TypeFor[myPtr](), ty}},
		{Shape{Kind: ShapePtr}, reflect.TypeFor[GPtr[string]](), []reflect.Type{reflect.TypeFor[GPtr[string]](), reflect.TypeFor[string]()}},
		{Shape{Kind: ShapePtr}, reflect.TypeFor[unsafe.Pointer](), nil},
		{Shape{Kind: ShapeChan, Dir: reflect.BothDir}, reflect.TypeFor[myChan](), []reflect.Type{reflect.TypeFor[myChan](), ty}},
		{Shape{Kind: ShapeChan, Dir: reflect.RecvDir}, reflect.TypeFor[myChan](), nil},
		{Shape{Kind: ShapeChan, Dir: reflect.RecvDir}, reflect.TypeFor[<-chan int](), []reflect.Type{reflect.TypeFor[<-chan int](), ty}},
		{DerefSelf, reflect.TypeFor[*myInt](), []reflect.Type{reflect.TypeFor[myInt]()}},
		{DerefSelf, reflect.TypeFor[**int](), []reflect.Type{reflect.TypeFor[*int]()}},
		{DerefSelf, reflect.TypeFor[myPtr](), nil},     // named: not syntactically *T
		{DerefSelf, reflect.TypeFor[GPtr[int]](), nil}, // a generic named pointer
		{DerefSelf, ty, nil},
		{Shape{Kind: ShapeDeref, Inner: &Shape{Kind: ShapeSlice}}, reflect.TypeFor[*mySlice](), []reflect.Type{reflect.TypeFor[mySlice](), ty}},
		{Shape{Kind: ShapeDeref, Inner: &Shape{Kind: ShapeMap}}, reflect.TypeFor[*map[int]bool](), []reflect.Type{reflect.TypeFor[map[int]bool](), ty, reflect.TypeFor[bool]()}},
	}
	deferred := func(s Shape) bool {
		for ; s.Kind == ShapeDeref; s = *s.Inner {
		}
		return DeferredShape[s.Kind]
	}
	for _, c := range cases {
		got, ok := ShapeArgs(c.s, c.d)
		if deferred(c.s) {
			// a deferred shape (notes/reflect-deferred.md): no type arguments; the case is kept
			// for when the shape returns
			if ok {
				t.Errorf("ShapeArgs(%v, %v) = %v of a deferred shape", c.s, c.d, got)
			}
			continue
		}
		if !ok {
			if c.want != nil {
				t.Errorf("ShapeArgs(%v, %v) none, want %v", c.s, c.d, c.want)
			}
			continue
		}
		if c.want == nil || !reflect.DeepEqual(got, c.want) {
			t.Errorf("ShapeArgs(%v, %v) = %v, want %v", c.s, c.d, got, c.want)
		}
	}
	mustStuck(t, "FuncResolveAt on nil", func() { FuncResolveAt([]Shape{Self}, "f", nil) })
	mustStuck(t, "FuncResolveAt arity", func() { FuncResolveAt([]Shape{Self, Self}, "f", 1) })
	if got := FuncResolveAt([]Shape{Self, DerefSelf}, "f", 1, (*mySlice)(nil)); !reflect.DeepEqual(got,
		[]reflect.Type{ty, reflect.TypeFor[mySlice]()}) {
		t.Errorf("FuncResolveAt two dispatch arguments: %v", got)
	}
	mustStuck(t, "FuncResolveAt deferred shape", func() { FuncResolveAt([]Shape{{Kind: ShapeSlice}}, "f", mySlice(nil)) })
}

// TokOf and Box (FuncResolveAt [self]) at the dynamic type are tokOf[T] and box[T] at the static
// type, for every non-interface corpus type; they are stuck on the nil interface.
func TestTokOfBox(t *testing.T) {
	for _, e := range corpus() {
		if !e.ptrOK {
			if e.x == nil {
				mustStuck(t, "TokOf(nil)", func() { TokOf(e.x) })
				mustStuck(t, "Box(nil)", func() { Box(e.x) })
			} else {
				// the dynamic type, not the interface type
				if TokOf(e.x) == e.tok {
					t.Errorf("TokOf of an interface-typed %v gave the interface's token", e.typ)
				}
			}
			continue
		}
		if got := TokOf(e.x); got != e.tokOf(e.x) || got != e.tok {
			t.Errorf("TokOf(%v) = %#v, tokOf[%v] = %#v, want %#v", e.typ, got, e.typ, e.tokOf(e.x), e.tok)
		}
		b, sb := Box(e.x), e.box(e.x)
		if reflect.TypeOf(b) != reflect.PointerTo(e.typ) || reflect.TypeOf(sb) != reflect.TypeOf(b) {
			t.Errorf("Box(%v): type %T, box: %T", e.typ, b, sb)
			continue
		}
		if !same(reflect.ValueOf(b).Elem().Interface(), e.x) || !same(e.load(b), e.x) {
			t.Errorf("Box(%v): *b = %v, want %v", e.typ, reflect.ValueOf(b).Elem(), e.x)
		}
		if e.typ.Size() > 0 && reflect.ValueOf(b).Pointer() == reflect.ValueOf(Box(e.x)).Pointer() {
			t.Errorf("Box(%v) twice gave one address", e.typ)
		}
	}
}

// Load, Alloc and PtrTok (FuncResolveAt [deref self]) on any(&v), v : T, are load[T], alloc[T]
// and ptrTok[T]; Alloc and PtrTok also take a token. Load of a nil *T is Go's nil dereference.
// They are stuck on nil, a named pointer type and a non-pointer.
func TestLoadAllocPtrTok(t *testing.T) {
	for _, e := range corpus() {
		p := e.addr()
		if got, want := Load(p), e.load(p); !same(got, want) || !same(got, e.x) {
			t.Errorf("Load(*%v) = %#v, load = %#v, want %#v", e.typ, got, want, e.x)
		}
		for _, arg := range []any{p, e.tok} {
			a, sa := Alloc(arg), e.alloc(arg)
			if reflect.TypeOf(a) != reflect.PointerTo(e.typ) || reflect.TypeOf(sa) != reflect.TypeOf(a) {
				t.Errorf("Alloc(%T) = %T, alloc = %T", arg, a, sa)
				continue
			}
			if !reflect.ValueOf(a).Elem().IsZero() {
				t.Errorf("Alloc(%T): not zero", arg)
			}
			if got := PtrTok(arg); got != e.ptrTok(arg) || got != Token(reflect.PointerTo(e.typ)) {
				t.Errorf("PtrTok(%T) = %#v", arg, got)
			}
		}
		if e.typ.Size() > 0 && reflect.ValueOf(Alloc(p)).Pointer() == reflect.ValueOf(p).Pointer() {
			t.Errorf("Alloc(*%v) returned its argument", e.typ)
		}
		// nil *T: Go's nil dereference in both
		p1, ok1 := catch(func() { Load(e.tok) })
		p2, ok2 := catch(func() { e.load(e.tok) })
		if !ok1 || !ok2 || !isRuntimeError(p1) || !isRuntimeError(p2) {
			t.Errorf("Load of a nil *%v: %v %v, load: %v %v", e.typ, ok1, p1, ok2, p2)
		}
	}
	for _, f := range []func(any) any{Load, Alloc, PtrTok} {
		mustStuck(t, "deref self on nil", func() { f(nil) })
		mustStuck(t, "deref self on a named pointer", func() { f(myPtr(&anInt)) })
		mustStuck(t, "deref self on a generic named pointer", func() { f(GPtr[int](&anInt)) })
		mustStuck(t, "deref self on an int", func() { f(3) })
		mustStuck(t, "deref self on unsafe.Pointer", func() { f(unsafe.Pointer(&anInt)) })
	}
	// an interface-typed variable: load gives its dynamic value
	var i myIface = impl(4)
	if got := Load(&i); got != any(impl(4)) {
		t.Errorf("Load(*myIface) = %#v", got)
	}
	var n error
	if got := Load(&n); got != nil {
		t.Errorf("Load(*error) of nil = %#v", got)
	}
}

// EqNilAt(any(x)) is x == nil at x's type for pointer, slice, map, chan, func and unsafe.Pointer
// types, named or not, nil, non-nil and non-nil empty; stuck on other kinds and on the nil
// interface.
func TestEqNilAt(t *testing.T) {
	var (
		np  *int
		ns  []int
		nm  map[string]int
		nc  chan int
		nf  func()
		nu  unsafe.Pointer
		nmp myPtr
		nms mySlice
		nmm myMap
		nmc myChan
		nmf myFunc
		nmu myUnsafe
		ngp GPtr[int]
	)
	es, em := []int{}, map[string]int{}
	ms0, mm0 := make([]int, 0), make(map[int]int)
	ch := make(chan int)
	cases := []struct {
		x    any
		want bool
	}{
		{np, np == nil}, {ns, ns == nil}, {nm, nm == nil}, {nc, nc == nil}, {nf, nf == nil},
		{nu, nu == nil}, {nmp, nmp == nil}, {nms, nms == nil}, {nmm, nmm == nil},
		{nmc, nmc == nil}, {nmf, nmf == nil}, {nmu, nmu == nil}, {ngp, ngp == nil},
		{&anInt, false}, {es, es == nil}, {em, em == nil}, {ms0, ms0 == nil}, {mm0, mm0 == nil},
		{ch, ch == nil}, {f1, false}, {myFunc(f1), false}, {unsafe.Pointer(&anInt), false},
		{(<-chan int)(ch), false}, {es[:0], es[:0] == nil}, {ns[:0], ns[:0] == nil},
	}
	for _, c := range cases {
		if got := EqNilAt(c.x); got != c.want {
			t.Errorf("EqNilAt(%T) = %v, want %v", c.x, got, c.want)
		}
		if got := reflect.ValueOf(c.x).IsNil(); got != c.want {
			t.Errorf("reflect IsNil(%T) = %v, want %v", c.x, got, c.want)
		}
	}
	if !(es != nil && ms0 != nil && em != nil && mm0 != nil && ns[:0] == nil) {
		t.Errorf("gc: non-nil empty slices and maps")
	}
	for _, x := range []any{0, "", struct{}{}, [0]int{}, true, 1.5, impl(1), S{}} {
		mustStuck(t, "EqNilAt "+reflect.TypeOf(x).String(), func() { EqNilAt(x) })
	}
	mustStuck(t, "EqNilAt nil interface", func() { EqNilAt(nil) })
}

// Store(p, x) is store at p's element type T: *p = x.(T), and the zero T for a nil x (an interface
// T); a failed assertion panics before the nil dereference, as in Go. AssertOk(t, x) is assertOk
// at t's type T: whether x.(T) succeeds, for concrete and interface T.
func TestStoreAssertOk(t *testing.T) {
	es := corpus()
	for _, e := range es {
		for _, f := range es {
			if f.x == nil {
				continue
			}
			ok := AssertOk(e.tok, f.x)
			if ok != e.assertOk(f.x) || ok != AssertOk(e.addr(), f.x) {
				t.Errorf("AssertOk(%v, %T) = %v, assertOk = %v", e.typ, f.x, ok, e.assertOk(f.x))
			}
			p, q := e.addr(), e.addr()
			p1, ok1 := catch(func() { Store(p, f.x) })
			p2, ok2 := catch(func() { e.store(q, f.x) })
			if ok1 != ok2 || ok1 == ok {
				t.Errorf("Store(*%v, %T): panicked %v (%v), store %v (%v)", e.typ, f.x, ok1, p1, ok2, p2)
				continue
			}
			if !ok1 && (!same(Load(p), Load(q)) || !same(Load(p), f.x)) {
				t.Errorf("Store(*%v, %T): %#v, store %#v", e.typ, f.x, Load(p), Load(q))
			}
		}
		if !e.ptrOK {
			// a nil x into an interface: the zero (nil) interface
			p, q := e.addr(), e.addr()
			Store(p, nil)
			e.store(q, nil)
			if Load(p) != nil || Load(q) != nil {
				t.Errorf("Store(*%v, nil) = %#v, store %#v", e.typ, Load(p), Load(q))
			}
		}
		if AssertOk(e.tok, nil) || e.assertOk(nil) {
			t.Errorf("AssertOk(%v, nil)", e.typ)
		}
		// a nil *T: the assertion first, then Go's nil dereference
		if e.ptrOK {
			p1, ok1 := catch(func() { Store(e.tok, e.x) })
			p2, ok2 := catch(func() { e.store(e.tok, e.x) })
			if !ok1 || !ok2 || !isRuntimeError(p1) || !isRuntimeError(p2) {
				t.Errorf("Store into a nil *%v: %v %v, store: %v %v", e.typ, ok1, p1, ok2, p2)
			}
		}
	}
	mustStuck(t, "Store on nil", func() { Store(nil, 1) })
	mustStuck(t, "Store on a named pointer", func() { Store(myPtr(&anInt), 1) })
	mustStuck(t, "AssertOk on nil", func() { AssertOk(nil, 1) })
	mustStuck(t, "AssertOk on an int", func() { AssertOk(3, 1) })
}

// FieldRefAt(any(&s), i) is any(&s.f_i): the same address, so writes through it reach s, for
// exported and embedded (value and pointer) fields and generic instances; stuck on an unexported
// field (private_test.go has more) and a blank one, an out-of-range index, a nil pointer, a named pointer type and a non-struct.
func TestFieldRefAt(t *testing.T) {
	s := S{A: 1, b: "b", Emb: Emb{2}, EmbP: &EmbP{3}, C: []int{4}, d: [2]byte{5, 6}}
	want := []any{&s.A, nil, nil, &s.Emb, &s.EmbP, &s.C, nil}
	for i, w := range want {
		if w == nil {
			mustStuck(t, "FieldRefAt unexported or blank field", func() { FieldRefAt(&s, i) })
			continue
		}
		if got := FieldRefAt(&s, i); got != w {
			t.Errorf("FieldRefAt(&s, %d) = %#v, want %#v", i, got, w)
		}
	}
	*FieldRefAt(&s, 0).(*int) = 10
	FieldRefAt(&s, 3).(*Emb).X = 20
	*FieldRefAt(&s, 4).(**EmbP) = &EmbP{30}
	(*FieldRefAt(&s, 5).(*[]int))[0] = 50
	if s.A != 10 || s.X != 20 || s.Y != 30 || s.C[0] != 50 {
		t.Errorf("writes through FieldRefAt did not reach s: %+v", s)
	}
	// the embedded field's own fields, through the embedded struct's address
	if FieldRefAt(FieldRefAt(&s, 3), 0) != any(&s.X) {
		t.Errorf("FieldRefAt of an embedded field's field")
	}
	g := Pair[string, []int]{"k", nil}
	if FieldRefAt(&g, 1) != any(&g.V) {
		t.Errorf("FieldRefAt of a generic instance")
	}
	var anon struct{ x, Y int }
	if FieldRefAt(&anon, 1) != any(&anon.Y) {
		t.Errorf("FieldRefAt of an unnamed struct")
	}
	mustStuck(t, "FieldRefAt index -1", func() { FieldRefAt(&s, -1) })
	mustStuck(t, "FieldRefAt index n", func() { FieldRefAt(&s, 7) })
	mustStuck(t, "FieldRefAt nil pointer", func() { FieldRefAt((*S)(nil), 0) })
	mustStuck(t, "FieldRefAt named pointer", func() { FieldRefAt(PS1(&s), 0) })
	mustStuck(t, "FieldRefAt non-struct", func() { FieldRefAt(&anInt, 0) })
	mustStuck(t, "FieldRefAt struct value", func() { FieldRefAt(s, 0) })
	mustStuck(t, "FieldRefAt nil", func() { FieldRefAt(nil, 0) })
	mustStuck(t, "FieldRefAt empty struct", func() { FieldRefAt(&struct{}{}, 0) })
}

// checkMap checks MapLen and MapEntries at K, E on m against mapLen[K, E], mapEntries[K, E] and
// the map itself: each entry once, in new variables.
func checkMap[K comparable, E any](t *testing.T, m map[K]E) {
	t.Helper()
	k, e := tok[K](), tok[E]()
	if n := MapLen(k, e, m); n != len(m) || n != mapLen[K, E](m) {
		t.Errorf("MapLen(%T) = %d, len %d", m, n, len(m))
	}
	for name, f := range map[string]func(any) ([]any, []any){
		"MapEntries": func(m any) ([]any, []any) { return MapEntries(k, e, m) },
		"mapEntries": mapEntries[K, E],
	} {
		ks, es := f(m)
		if len(ks) != len(m) || len(es) != len(m) || (ks == nil) != (len(m) == 0) || (es == nil) != (len(m) == 0) {
			t.Errorf("%s(%T): %d keys, %d elems, len %d", name, m, len(ks), len(es), len(m))
			continue
		}
		seen := map[K]bool{}
		nan := 0
		for i := range ks {
			kp, ep := ks[i].(*K), es[i].(*E)
			if *kp != *kp {
				nan++
				continue
			}
			if seen[*kp] {
				t.Errorf("%s(%T): key %v twice", name, m, *kp)
			}
			seen[*kp] = true
			if v, ok := m[*kp]; !ok || !same(any(v), any(*ep)) {
				t.Errorf("%s(%T): %v -> %v, map %v", name, m, *kp, *ep, v)
			}
		}
		if len(seen)+nan != len(m) {
			t.Errorf("%s(%T): %d keys and %d NaNs of %d entries", name, m, len(seen), nan, len(m))
		}
		// the entries are copies
		for i := range es {
			var zero E
			*es[i].(*E) = zero
		}
		for i := range ks {
			for j := range i {
				if reflect.TypeFor[K]().Size() > 0 && ks[i] == ks[j] {
					t.Errorf("%s(%T): keys %d and %d share a variable", name, m, i, j)
				}
			}
		}
	}
}

// MapLen and MapEntries (FuncResolveAt [deref self, deref self]) are len and one range over the
// map: nil and empty maps, NaN keys (each entry produced), interface keys and elements (pointers
// to the interface type); Go's failed assertion on any other type, a named map type among them;
// stuck on a dispatch argument that is not an unnamed pointer.
func TestMapLenEntries(t *testing.T) {
	checkMap(t, map[string]int{"a": 1, "b": 2, "c": 3})
	checkMap(t, map[string]int{})
	checkMap(t, map[string]int(nil))
	checkMap(t, map[myString]bool{"x": true, "y": false})
	checkMap(t, map[any]error{1: nil, "a": nil, nil: nil})
	checkMap(t, map[*int][]int{nil: {1}, &anInt: nil})
	checkMap(t, map[Emb]S{{1}: {A: 1}, {2}: {b: "b"}})
	checkMap(t, map[struct{}]struct{}{{}: {}})
	nan := math.NaN()
	checkMap(t, map[float64]int{nan: 1, 0: 2, -nan: 1, 1.5: 3})
	m := map[string]int{"a": 1}
	_, es := MapEntries(tok[string](), tok[int](), m)
	*es[0].(*int) = 7
	if m["a"] != 1 {
		t.Errorf("a write through MapEntries reached the map")
	}
	for name, x := range map[string]any{"named": myMap{"a": 1}, "elem": map[string]bool{}, "key": map[myString]int{}, "nil": nil, "int": 3} {
		for _, f := range []func(){
			func() { MapLen(tok[string](), tok[int](), x) }, func() { mapLen[string, int](x) },
			func() { MapEntries(tok[string](), tok[int](), x) }, func() { mapEntries[string, int](x) },
		} {
			if p, ok := catch(f); !ok || IsStuck(p) {
				t.Errorf("map helper on %s: panicked %v (%v), want Go's failed assertion", name, ok, p)
			}
		}
	}
	mustStuck(t, "MapLen nil key token", func() { MapLen(nil, tok[int](), m) })
	mustStuck(t, "MapLen named pointer", func() { MapLen(tok[string](), myPtr(nil), m) })
	mustStuck(t, "MapEntries of a value", func() { MapEntries("", tok[int](), m) })
}
