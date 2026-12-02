package diff

// The reflectlite model's Type.Comparable (goose/model/overlay/internal/reflectlite/type.go, real's
// t.Equal != nil) against three oracles of the real Go, on a corpus of comparable and incomparable
// types (functions, maps, slices, and arrays and structs that contain them, nested, named, blank
// fields, zero-length arrays): reflect.Type.Comparable (the same abi field), context.WithValue
// (which panics "key is not comparable" by the real internal/reflectlite's Comparable), and the
// run-time == of two zero values in interfaces (which panics on an incomparable dynamic type).
// The model must return Go's answer and never be stuck on these types.

import (
	"context"
	"reflect"
	"strings"
	"testing"
	"unsafe"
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
			p, v := panics(func() { context.WithValue(context.Background(), z, nil) })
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
