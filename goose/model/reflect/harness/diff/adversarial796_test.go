package diff

// Adversarial cases of the review of perennial#796 (FieldByName, FieldByIndex, AssignableTo):
// generic and alias embeddings, local types, tags, channel directions, pointer receivers, and
// the Index of a field found by name, which is Field's (staticInts). advT is assignable to advI
// in the Lean model but not in Go (docs/KNOWN_LIMITATIONS.md, `error` and
// `interface{ Error() string }` are one type), which this harness, over the real reflect,
// cannot show.

import (
	"reflect"
	"testing"
	"unsafe"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

type advG[T any] struct{ V T }
type advGS[T any] []T
type advInner struct{ A int }
type advAlias = advInner
type advP *int
type advPS *advInner
type advMyAny interface{}
type advSl []struct {
	A int `json:"a"`
}
type advCh chan int
type advRO <-chan int
type advFn func(...int)
type advI interface{ M() error }
type advT struct{}

func (advT) M() interface{ Error() string } { return nil }

type advPR struct{}

func (*advPR) M() error { return nil }

type advAlias2 = advG[string]

type advEmb struct {
	advG[int]
	*advInner
	advAlias2
	_ int
	é int
	B int
}

func advLocal1() any { type L1 int; return (*L1)(nil) }
func advLocal2() any { type L1 int; return (*L1)(nil) }

func TestAdvAssignable(t *testing.T) {
	l := newStuckLog(t)
	ts := []any{
		tk[advG[int]](), tk[advG[string]](), tk[*advG[int]](), tk[advGS[int]](), tk[[]int](), tk[[]string](),
		tk[advInner](), tk[advAlias](), tk[struct{ A int }](), tk[struct {
			A int `json:"a"`
		}](), tk[advP](), tk[*int](), tk[advPS](), tk[*advInner](), tk[any](), tk[interface{}](), tk[advMyAny](),
		tk[advSl](), tk[[]struct {
			A int `json:"a"`
		}](), tk[[]struct{ A int }](), tk[advCh](), tk[advRO](), tk[chan int](), tk[<-chan int](), tk[chan<- int](),
		tk[advFn](), tk[func(...int)](), tk[func([]int)](), tk[advI](), tk[advT](), tk[*advT](), tk[advPR](), tk[*advPR](),
		tk[error](), tk[interface{ Error() string }](), tk[[]error](), tk[[]interface{ Error() string }](),
		tk[[]any](), tk[[]interface{}](), tk[*any](), tk[[3]int](), tk[[4]int](), tk[map[int]any](), tk[map[int]interface{}](),
		advLocal1(), advLocal2(), tk[uint8](), tk[byte](), tk[rune](), tk[int32](), tk[[]byte](), tk[[]uint8](),
		tk[advEmb](), tk[*advEmb](), tk[unsafe.Pointer](),
	}
	for _, vt := range ts {
		V, mV := reflect.TypeOf(vt).Elem(), modelOf(vt)
		for _, tt := range ts {
			T, mT := reflect.TypeOf(tt).Elem(), modelOf(tt)
			l.cmp("AssignableTo", "AssignableTo("+V.String()+" to "+T.String()+")",
				run(func() any { return V.AssignableTo(T) }), run(func() any { return mV.AssignableTo(mT) }))
		}
	}
	l.finish()
}

func TestAdvFieldByName(t *testing.T) {
	cases := []any{advEmb{}, &advEmb{}, advG[int]{}, struct{ advG[int] }{}, struct{ *advInner }{}, struct {
		_ int
		A int
	}{}}
	names := []string{"advG", "advInner", "advAlias2", "_", "é", "B", "A", "V", "", "Missing"}
	for _, c := range cases {
		g, m := reflect.TypeOf(c), rm.TypeOf(c)
		for _, n := range names {
			gO := run(func() any { f, ok := g.FieldByName(n); return [3]any{f.Name, f.Index, ok} })
			mO := run(func() any { f, ok := m.FieldByName(n); return [3]any{f.Name, f.Index, ok} })
			if !mO.stuck {
				if gO.panicked != mO.panicked {
					t.Errorf("%T.FieldByName(%q): Go %s model %s", c, n, desc(gO), desc(mO))
				} else if !gO.panicked {
					gv, mv := gO.val.([3]any), mO.val.([3]any)
					if gv[0] != mv[0] || gv[2] != mv[2] || !reflect.DeepEqual(gv[1], mv[1]) {
						t.Errorf("%T.FieldByName(%q): Go %v model %v", c, n, gv, mv)
					}
				}
			}
			gV := run(func() any { return reflect.ValueOf(c).FieldByName(n).IsValid() })
			mV := run(func() any { return rm.ValueOf(c).FieldByName(n).IsValid() })
			if !mV.stuck && (gV.panicked != mV.panicked || !gV.panicked && gV.val != mV.val) {
				t.Errorf("Value %T.FieldByName(%q): Go %s model %s", c, n, desc(gV), desc(mV))
			}
		}
	}
	type node struct {
		*advInner
		X any
		N int
	}
	vals := []any{node{}, &node{}, node{advInner: &advInner{}}, node{X: advInner{}}, 3}
	idxs := [][]int{nil, {}, {0}, {0, 0}, {1, 0}, {2, 0}, {-1}, {5}, {0, -1}, {0, 1}}
	for _, v := range vals {
		for _, ix := range idxs {
			gO := run(func() any { return reflect.ValueOf(v).FieldByIndex(ix).Kind().String() })
			mO := run(func() any { return rm.ValueOf(v).FieldByIndex(ix).Kind().String() })
			if !mO.stuck && (gO.panicked != mO.panicked || !gO.panicked && gO.val != mO.val) {
				t.Errorf("%T.FieldByIndex(%v): Go %s model %s", v, ix, desc(gO), desc(mO))
			}
			if mO.stuck {
				t.Logf("stuck %T %v (Go %s)", v, ix, desc(gO))
			}
		}
		for _, ix := range idxs {
			gO := run(func() any { return reflect.Value{}.FieldByIndex(ix).Kind().String() })
			mO := run(func() any { return rm.Value{}.FieldByIndex(ix).Kind().String() })
			if !mO.stuck && (gO.panicked != mO.panicked) {
				t.Errorf("zero.FieldByIndex(%v): Go %s model %s", ix, desc(gO), desc(mO))
			}
		}
	}
	// Index of a top-level field: len/cap and sharing
	type wide struct{ A, B int }
	g0, _ := reflect.TypeOf(wide{}).FieldByName("B")
	m0, _ := rm.TypeOf(wide{}).FieldByName("B")
	g1 := reflect.TypeOf(advInner{}).Field(0)
	m1 := rm.TypeOf(advInner{}).Field(0)
	t.Logf("Go len %d cap %d; model len %d cap %d", len(g0.Index), cap(g0.Index), len(m0.Index), cap(m0.Index))
	if cap(g0.Index) != cap(m0.Index) || len(g0.Index) != len(m0.Index) {
		t.Errorf("Index shape differs")
	}
	if &g0.Index[0] != &reflect.TypeOf(wide{}).Field(1).Index[0] || &m0.Index[0] != &rm.TypeOf(wide{}).Field(1).Index[0] {
		t.Errorf("FieldByName's Index is not Field's")
	}
	if (&g1.Index[0] == &reflect.TypeOf(struct{ Z int }{}).Field(0).Index[0]) != (&m1.Index[0] == &rm.TypeOf(struct{ Z int }{}).Field(0).Index[0]) {
		t.Errorf("sharing differs")
	}
}
