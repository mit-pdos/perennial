package diff

// A Type of the caller's own: a struct embedding a Type implements Type through the promoted
// methods (and, in the model, the promoted tok). Real New, Zero and MakeSlice assert
// typ.(*rtype) and panic on it; the model must not return (it is stuck: typeTok), and where
// real panics before the assertion (MakeSlice's checks) the model panics identically.

import (
	"reflect"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

type embReal struct{ reflect.Type }
type embModel struct{ rm.Type }

func TestEmbeddedType(t *testing.T) {
	tys := corpusTypes()
	for _, c := range slices() {
		tys = append(tys, reflect.TypeOf(c.p()).Elem())
	}
	for _, ty := range tys {
		mt := modelType(ty)
		name := "embedded " + ty.String()
		ops := []struct {
			op   string
			g, m func() any
		}{
			{"New", func() any { return sumReal(reflect.New(embReal{ty})) },
				func() any { return sumModel(rm.New(embModel{mt})) }},
			{"Zero", func() any { return sumReal(reflect.Zero(embReal{ty})) },
				func() any { return sumModel(rm.Zero(embModel{mt})) }},
			{"MakeSlice(1,2)", func() any { return sumReal(reflect.MakeSlice(embReal{ty}, 1, 2)) },
				func() any { return sumModel(rm.MakeSlice(embModel{mt}, 1, 2)) }},
			{"MakeSlice(-1,2)", func() any { return sumReal(reflect.MakeSlice(embReal{ty}, -1, 2)) },
				func() any { return sumModel(rm.MakeSlice(embModel{mt}, -1, 2)) }},
			{"MakeSlice(2,1)", func() any { return sumReal(reflect.MakeSlice(embReal{ty}, 2, 1)) },
				func() any { return sumModel(rm.MakeSlice(embModel{mt}, 2, 1)) }},
		}
		for _, o := range ops {
			g, m := run(o.g), run(o.m)
			if !g.panicked {
				t.Errorf("%s(%s): Go returns %v (expected a panic)", o.op, name, g.val)
			}
			if !m.panicked && !m.stuck {
				t.Errorf("%s(%s): the model returns %v where Go panics: %s", o.op, name, m.val, desc(g))
			}
			if m.panicked && !m.stuck && m.pv != g.pv {
				t.Errorf("%s(%s): the model panics %q, Go %q", o.op, name, m.pv, g.pv)
			}
		}
	}
}
