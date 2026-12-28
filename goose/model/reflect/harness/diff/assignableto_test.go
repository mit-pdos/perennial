package diff

// Type.AssignableTo of the reflect model against the real one: every pair of the type corpus of
// reflectlite_test.go, a nil argument, and the pairs the assignability rules single out. The model may be stuck
// where Go returns (logged), but never returns or panics differently.

import (
	"reflect"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

func modelOf(tok any) rm.Type { return rm.TypeOf(tok).Elem() }

func TestAssignableTo(t *testing.T) {
	l := newStuckLog(t)
	ts := typeCorpus()
	for _, vt := range ts {
		V, mV := reflect.TypeOf(vt).Elem(), modelOf(vt)
		for _, tt := range ts {
			T, mT := reflect.TypeOf(tt).Elem(), modelOf(tt)
			l.cmp("AssignableTo "+V.Kind().String()+"/"+T.Kind().String(), "AssignableTo("+V.String()+" to "+T.String()+")",
				run(func() any { return V.AssignableTo(T) }), run(func() any { return mV.AssignableTo(mT) }))
		}
		l.cmp("AssignableTo nil", "AssignableTo("+V.String()+", nil)",
			run(func() any { return V.AssignableTo(nil) }), run(func() any { return mV.AssignableTo(nil) }))
	}
	l.finish()
}

// The pairs that the rules treat specially: what Go says, and whether the model decides it.
func TestAssignableToCases(t *testing.T) {
	type named []int
	for _, c := range []struct {
		name    string
		v, t    any
		want    bool
		decided bool
	}{
		{"identical defined types", tk[S](), tk[S](), true, true},
		{"identical pointers", tk[*S](), tk[*S](), true, true},
		{"identical slices of a defined type", tk[[]S](), tk[[]S](), true, true},
		{"defined to its unnamed underlying type", tk[named](), tk[[]int](), true, false},
		{"unnamed to a defined type", tk[[]int](), tk[named](), true, false},
		{"two defined types of one underlying type", tk[sameUnder1](), tk[sameUnder2](), false, true},
		{"unnamed types of one kind", tk[[]int](), tk[[]string](), false, true},
		{"int to a defined int", tk[int](), tk[myInt](), false, true},
		{"bidirectional channel to receive-only", tk[chan int](), tk[<-chan int](), true, false},
		{"bidirectional channel to send-only", tk[chan int](), tk[chan<- int](), true, false},
		{"receive-only channel to bidirectional", tk[<-chan int](), tk[chan int](), false, false},
		{"defined channel to receive-only", tk[myChan](), tk[<-chan int](), true, false},
		{"implements", tk[*E1](), tk[error](), true, true},
		{"only the pointer implements", tk[E1](), tk[error](), false, true},
		{"anything to any", tk[int](), tk[any](), true, true},
		{"interface to a type that implements it", tk[error](), tk[*E1](), false, true},
		{"interface to the same interface", tk[myErrIface](), tk[myErrIface](), true, true},
		{"error to error", tk[error](), tk[error](), true, false},
		{"interface to a smaller interface", tk[myErrIface](), tk[error](), true, false},
		{"interface to a larger interface", tk[error](), tk[myErrIface](), false, false},
	} {
		V, T := reflect.TypeOf(c.v).Elem(), reflect.TypeOf(c.t).Elem()
		if got := V.AssignableTo(T); got != c.want {
			t.Errorf("%s: Go says %v", c.name, got)
		}
		o := run(func() any { return modelOf(c.v).AssignableTo(modelOf(c.t)) })
		switch {
		case o.stuck == c.decided:
			t.Errorf("%s: model %s, want it decided: %v", c.name, desc(o), c.decided)
		case c.decided && (o.panicked || o.val != any(c.want)):
			t.Errorf("%s: model %s, want %v", c.name, desc(o), c.want)
		}
	}
}
