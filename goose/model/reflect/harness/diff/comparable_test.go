package diff

// The reflectlite model's Type.Comparable (goose/model/overlay/internal/reflectlite/type.go, real's
// t.Equal != nil) against three oracles of the real Go, on a corpus of comparable and incomparable
// types (functions, maps, slices, and arrays and structs that contain them, nested, named, blank
// fields, zero-length arrays): reflect.Type.Comparable (the same abi field), context.WithValue
// (which panics "key is not comparable" by the real internal/reflectlite's Comparable), and the
// run-time == of two zero values in interfaces (which panics on an incomparable dynamic type).
// The model must return Go's answer and never be stuck on these types. TestReflectliteComparableValues
// calls the model as WithValue does, TypeOf(key).Comparable() on a value, on the corpus's zero values
// and more keys (embedded fields, blank-only structs, generics, recursion through pointers and slices,
// aliases, sync and time types, deep nesting, types comparable whose == panics at run time on the
// value held); and checks that the model is stuck (Go returns) on a type that holds a
// go.layoutModelled type such as reflect.Value, unless an incomparable field comes first.

import (
	"context"
	"reflect"
	"strings"
	"sync"
	"testing"
	"time"
	"unsafe"

	rlm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectlitemodel"
)

type cmpKey struct{}
type cmpNamedKey struct{ name string }
type cmpBadKey struct{ b []byte }
type cmpArrBad [2]cmpBadKey
type cmpEmbedsBad struct{ cmpBadKey }
type cmpEmbedsGood struct {
	cmpKey
	p *cmpBadKey
}
type cmpMyFunc func()
type cmpMyMap map[int]int
type cmpMySlice []int
type cmpMyInt int
type cmpG[T any] struct{ v T }
type cmpIface interface{ M() }

// comparableCorpus is each type's token with whether the Go spec makes it comparable.
func comparableCorpus() []struct {
	tok  any
	want bool
} {
	type c = struct {
		tok  any
		want bool
	}
	return []c{
		// the kinds that are always comparable
		{tk[bool](), true}, {tk[int](), true}, {tk[int8](), true}, {tk[int16](), true},
		{tk[int32](), true}, {tk[int64](), true}, {tk[uint](), true}, {tk[uint8](), true},
		{tk[uint16](), true}, {tk[uint32](), true}, {tk[uint64](), true}, {tk[uintptr](), true},
		{tk[float32](), true}, {tk[float64](), true}, {tk[complex64](), true},
		{tk[complex128](), true}, {tk[string](), true}, {tk[unsafe.Pointer](), true},
		{tk[*int](), true}, {tk[*[]int](), true}, {tk[**func()](), true}, {tk[*cmpBadKey](), true},
		{tk[chan int](), true}, {tk[chan []int](), true}, {tk[<-chan func()](), true},
		{tk[chan<- map[int]int](), true},
		{tk[any](), true}, {tk[error](), true}, {tk[cmpIface](), true},
		{tk[cmpMyInt](), true},
		// functions, maps, slices
		{tk[func()](), false}, {tk[func(int) int](), false}, {tk[cmpMyFunc](), false},
		{tk[map[int]int](), false}, {tk[map[string][]int](), false}, {tk[cmpMyMap](), false},
		{tk[[]int](), false}, {tk[[][]int](), false}, {tk[[]func()](), false},
		{tk[cmpMySlice](), false}, {tk[[]byte](), false},
		// arrays: the element type's answer, whatever the length
		{tk[[3]int](), true}, {tk[[0]int](), true}, {tk[[2][2]int](), true}, {tk[[0]struct{}](), true},
		{tk[[2][]int](), false}, {tk[[0][]int](), false}, {tk[[0]func()](), false},
		{tk[[1]map[int]int](), false}, {tk[[2][3]func()](), false}, {tk[cmpArrBad](), false},
		{tk[[1]*[]int](), true},
		// structs: every field's type
		{tk[struct{}](), true}, {tk[cmpKey](), true}, {tk[cmpNamedKey](), true},
		{tk[struct {
			a int
			b string
		}](), true},
		{tk[struct{ f func() }](), false}, {tk[struct{ _ []int }](), false},
		{tk[struct{ _ [0]func() }](), false},
		{tk[struct {
			a int
			m map[int]int
		}](), false},
		{tk[struct{ x struct{ y []int } }](), false},
		{tk[struct{ x [1]struct{ f func() } }](), false},
		{tk[struct{ p *struct{ s []int } }](), true}, {tk[struct{ a any }](), true},
		{tk[struct{ c chan []int }](), true},
		{tk[cmpBadKey](), false}, {tk[cmpEmbedsBad](), false}, {tk[cmpEmbedsGood](), true},
		{tk[cmpG[int]](), true}, {tk[cmpG[[]int]](), false}, {tk[cmpG[cmpG[func()]]](), false},
		{tk[[2]cmpG[string]](), true},
	}
}

// panics reports whether f panics, and with what.
func panics(f func()) (p bool, v any) {
	defer func() {
		if r := recover(); r != nil {
			p, v = true, r
		}
	}()
	f()
	return false, nil
}

func TestReflectliteComparable(t *testing.T) {
	for _, c := range comparableCorpus() {
		T := reflect.TypeOf(c.tok).Elem()
		name := T.String()
		// the oracles of the real Go
		if got := T.Comparable(); got != c.want {
			t.Errorf("%s: reflect's Comparable %v, corpus says %v", name, got, c.want)
		}
		if T.Kind() != reflect.Interface {
			z := reflect.Zero(T).Interface()
			p, v := panics(func() { _ = context.WithValue(context.Background(), z, nil) })
			if p != !c.want || p && v != "key is not comparable" {
				t.Errorf("%s: context.WithValue panics %v (%v), want %v", name, p, v, !c.want)
			}
			p, v = panics(func() { _ = z == reflect.Zero(T).Interface() })
			if p != !c.want || p && !strings.Contains(v.(error).Error(), "comparing uncomparable type") {
				t.Errorf("%s: == panics %v (%v), want %v", name, p, v, !c.want)
			}
		}
		// the model
		o := run(func() any { return liteOf(c.tok).Comparable() })
		switch {
		case o.stuck || o.panicked:
			t.Errorf("%s: the model's Comparable is stuck or panics: %s", name, desc(o))
		case o.val != c.want:
			t.Errorf("%s: the model's Comparable %v, Go's %v", name, o.val, c.want)
		}
	}
	// the corpus of the other tests: the model against reflect's Comparable
	for _, tok := range typeCorpus() {
		T := reflect.TypeOf(tok).Elem()
		o := run(func() any { return liteOf(tok).Comparable() })
		if o.stuck || o.panicked || o.val != T.Comparable() {
			t.Errorf("%s: the model's Comparable %s, reflect's %v", T, desc(o), T.Comparable())
		}
	}
}

// More keys, after the review of the model (r1).

type cmpvF func()
type cmpvIface interface{ M() }
type cmpvEmbIface struct{ cmpvIface }
type cmpvEmbFunc struct{ cmpvF }
type cmpvEmbPtrF struct{ *cmpvF }
type cmpvBlanks struct {
	_ int
	_ string
	_ [0]map[int]int
}
type cmpvBlanks2 struct {
	_ int
	_ string
}
type cmpvArr0Map [0]map[string]int
type cmpvNamedArrF [3]cmpvF
type cmpvG2[K comparable, V any] struct {
	k K
	v [0]V
}
type cmpvRec struct {
	next *cmpvRec
	kids []*cmpvRec
}
type cmpvRecPtr struct{ next *cmpvRecPtr }
type cmpvAlias = struct{ f func() }
type cmpvOverAlias cmpvAlias
type cmpvMutexed struct {
	mu sync.Mutex
	n  int
}
type cmpvOnce struct{ o sync.Once }
type cmpvTime struct{ t time.Time }
type cmpvDeep struct {
	a [2]struct {
		b [1]struct {
			c [0]struct{ d []int }
		}
	}
}
type cmpvChan chan func()
type cmpvMany struct {
	a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 int
	b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 string
	z                                      []int
}
type cmpvG1[T any] struct{ x [1]T }
type cmpvBig [1 << 30]func()
type cmpvEmptyIfaceArr [4]any
type cmpvComplex struct {
	c complex128
	u unsafe.Pointer
	s string
	f float64
}

func cmpvCorpus() []any {
	return []any{
		cmpvEmbIface{}, cmpvEmbFunc{}, cmpvEmbPtrF{}, cmpvBlanks{}, cmpvBlanks2{}, cmpvArr0Map{}, cmpvNamedArrF{},
		cmpvG2[int, func()]{}, cmpvG2[int, int]{}, cmpvG2[string, []int]{}, cmpvRec{}, cmpvRecPtr{},
		cmpvAlias{}, cmpvOverAlias{}, cmpvMutexed{}, cmpvOnce{}, cmpvTime{}, cmpvDeep{}, cmpvChan(nil), cmpvMany{},
		cmpvG1[func()]{}, cmpvG1[int]{}, cmpvG1[[0]func()]{}, cmpvG1[cmpvIface]{}, cmpvEmptyIfaceArr{},
		cmpvComplex{}, struct{ _ func() }{}, struct{ a, _ int }{}, [0][0]func(){},
		[0]struct{ _ []int }{}, struct{ e struct{} }{}, struct{ x [0]chan []int }{},
		&cmpvRec{}, (func())(nil), map[int]int(nil), []int(nil), complex64(1), "s", uintptr(0),
		struct {
			a any
			b error
		}{a: func() {}, b: nil}, // type comparable, == would panic at run time
		[1]any{[]int{}},
	}
}


type cmpvHasVal struct{ v reflect.Value }
type cmpvHasValBad struct {
	f func()
	v reflect.Value
}

// TestReflectliteComparableValues: the model on WithValue's path, TypeOf(key).Comparable().
func TestReflectliteComparableValues(t *testing.T) {
	var keys []any
	for _, c := range comparableCorpus() {
		T := reflect.TypeOf(c.tok).Elem()
		if T.Kind() != reflect.Interface {
			keys = append(keys, reflect.Zero(T).Interface())
		}
	}
	keys = append(keys, cmpvCorpus()...)
	for _, z := range keys {
		T := reflect.TypeOf(z)
		want := T.Comparable()
		p, v := panics(func() { _ = context.WithValue(context.Background(), z, nil) })
		if p != !want || p && v != "key is not comparable" {
			t.Errorf("%s: context.WithValue panics %v (%v), reflect's Comparable %v", T, p, v, want)
		}
		o := run(func() any { return rlm.TypeOf(z).Comparable() })
		switch {
		case o.stuck || o.panicked:
			t.Errorf("%s: the model's TypeOf(key).Comparable() is stuck or panics: %s", T, desc(o))
		case o.val != want:
			t.Errorf("%s: the model's TypeOf(key).Comparable() %v, Go's %v", T, o.val, want)
		}
	}
	// the big array type, only as a token (a value would be 8 GiB)
	o := run(func() any { return rlm.TypeOf((*cmpvBig)(nil)).Elem().Comparable() })
	if o.stuck || o.panicked || o.val != reflect.TypeFor[cmpvBig]().Comparable() {
		t.Errorf("cmpvBig: the model %s, Go's %v", desc(o), reflect.TypeFor[cmpvBig]().Comparable())
	}
	// a go.layoutModelled type reached by value: stuck (Go returns true), the model being less
	// defined; an incomparable field before it answers false; a pointer to it is comparable
	for _, c := range []struct {
		key   any
		stuck bool
	}{
		{reflect.Value{}, true}, {cmpvHasVal{}, true}, {[1]reflect.Value{}, true},
		{cmpvHasValBad{}, false}, {&cmpvHasVal{}, false},
	} {
		want := reflect.TypeOf(c.key).Comparable()
		o := run(func() any { return rlm.TypeOf(c.key).Comparable() })
		switch {
		case c.stuck && !o.stuck:
			t.Errorf("%T: the model %s, expected stuck (Go %v)", c.key, desc(o), want)
		case !c.stuck && (o.stuck || o.panicked || o.val != want):
			t.Errorf("%T: the model %s, Go %v", c.key, desc(o), want)
		}
	}
}
