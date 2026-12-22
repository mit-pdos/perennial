package diff

import (
	"fmt"
	"math"
	"reflect"
	"testing"

	rm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectmodel"
)

// Compare successful calls and panic payloads. Require the documented gaps to
// be stuck, so accidentally returning a dummy value also fails the test.
func TestFormatValues(t *testing.T) {
	type bytes []byte
	type octet uint8
	type single float32
	type double float64
	type embedded struct{ A int }
	type record struct {
		embedded
		_       int
		private string
		B       bool
	}
	r := newReport(t)
	for _, c := range append(values(),
		e[any]("nil interface", nil), e("single", single(-1.75)), e("double", double(math.Inf(-1))),
		e("negative zero", math.Copysign(0, -1)), e("smallest float32", float32(math.SmallestNonzeroFloat32)),
		e("NaN", math.Float64frombits(0x7ff8000000000007)),
		e("complex64", complex64(1+2i)), e("complex128", complex128(-1i)),
		e("nil bytes", []byte(nil)), e("empty bytes", []byte{}), e("bytes", []byte{0, 255}),
		e("named bytes", bytes{3, 4}), e("named elements", []octet{1}),
		e("bytes array", [2]byte{1, 2}), e("other array", [2]int{}), e("other slice", []int{2}),
		e("record", record{}), e("empty struct", struct{}{}),
	) {
		for _, addr := range []bool{false, true} {
			g, m := reflect.ValueOf(c.x), rm.ValueOf(c.x)
			if addr {
				g, m = reflect.ValueOf(c.p).Elem(), rm.ValueOf(c.p).Elem()
			}
			check := func(op string, gap bool, real, model func() any) {
				t.Helper()
				name := fmt.Sprintf("%s(addr=%t).%s", c.name, addr, op)
				a, b := run(real), run(model)
				if gap {
					if !b.stuck || a.panicked {
						t.Errorf("%s: Go %s, model %s", name, desc(a), desc(b))
					}
					return
				}
				if b.stuck {
					t.Errorf("%s: unexpectedly stuck", name)
					return
				}
				r.cmp(name, a, b)
			}
			k := g.Kind()
			check("Float", false, func() any { return math.Float64bits(g.Float()) }, func() any { return math.Float64bits(m.Float()) })
			check("Complex", k == reflect.Complex64 || k == reflect.Complex128, func() any { return g.Complex() }, func() any { return m.Complex() })
			byteElements := (k == reflect.Array || k == reflect.Slice) && g.Type().Elem().Kind() == reflect.Uint8
			missingBytes := byteElements && (k == reflect.Array && g.CanAddr() || k == reflect.Slice && g.Type().Elem() != reflect.TypeOf(byte(0)))
			check("Bytes", missingBytes, func() any { return g.Bytes() }, func() any { return m.Bytes() })
			if k == reflect.Struct {
				check("NumField", false, func() any { return g.NumField() }, func() any { return m.NumField() })
				for _, i := range []int{-1, 0, g.NumField() - 1, g.NumField()} {
					check(fmt.Sprintf("Field(%d)", i), i >= 0 && i < g.NumField(), func() any { return sumReal(g.Field(i)) }, func() any { return sumModel(m.Field(i)) })
				}
			} else {
				check("Field", false, func() any { return g.Field(0) }, func() any { return m.Field(0) })
				r.cmp(c.name+".NumField", run(func() any { return g.NumField() }), run(func() any { return m.NumField() }))
			}
		}
	}
	r.finish()
}

func TestFormatBytesAlias(t *testing.T) {
	type named []byte
	for _, x := range []any{make([]byte, 2, 5), make(named, 2, 5)} {
		g, m := reflect.ValueOf(x).Bytes(), rm.ValueOf(x).Bytes()
		if len(m) != len(g) || cap(m) != cap(g) {
			t.Fatalf("%T: got len/cap %d/%d, want %d/%d", x, len(m), cap(m), len(g), cap(g))
		}
		m[1] = 37
		if g[1] != 37 {
			t.Errorf("%T: mutation lost", x)
		}
		g[:cap(g)][3] = 91
		if m[:cap(m)][3] != 91 {
			t.Errorf("%T: spare capacity does not alias", x)
		}
	}
}
