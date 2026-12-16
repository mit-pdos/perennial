package diff

import (
	"reflect"
	"sort"
	"testing"

	rlm "github.com/mit-pdos/perennial/goose/model/reflect/harness/reflectlitemodel"
)

// TestReflectliteLen: the reflectlite model's Value.Len (goose/model/overlay/internal/
// reflectlite/value.go) agrees with Go's on every corpus value, ValueOf(x) and
// ValueOf(&x).Elem(), and on slices and strings of several lengths and named types. Real
// reflectlite's Len (go1.26.11 internal/reflectlite/value.go:337) is reflect's without the
// pointer-to-array case (it panics there with the same ValueError), so the reference is
// reflect.Value.Len except on a Pointer, where it is that panic. The model is stuck, by design,
// on a channel or a map, where Go returns: required stuck there.
func TestReflectliteLen(t *testing.T) {
	r := newReport(t)
	type myStr string
	type myBytes []byte
	extra := []entry{
		e("[]int len 3", []int{1, 2, 3}), e("[]int cap 9", make([]int, 2, 9)),
		e("[]string sub", []string{"a", "b", "c", "d"}[1:3]), e("myBytes", myBytes("hello")),
		e("myStr", myStr("héllo")), e("long string", "0123456789abcdef"),
		e("[]struct{}", make([]struct{}, 5)),
	}
	for _, c := range append(values(), extra...) {
		x, p := c.x, c.p
		pairs := []struct {
			name string
			g    func() reflect.Value
			m    func() rlm.Value
		}{
			{"ValueOf(" + c.name + ")", func() reflect.Value { return reflect.ValueOf(x) }, func() rlm.Value { return rlm.ValueOf(x) }},
			{"ValueOf(&" + c.name + ").Elem()", func() reflect.Value { return reflect.ValueOf(p).Elem() }, func() rlm.Value { return rlm.ValueOf(p).Elem() }},
		}
		for _, pr := range pairs {
			g, m := pr.g(), pr.m()
			mO := run(func() any { return m.Len() })
			if g.IsValid() && (g.Kind() == reflect.Chan || g.Kind() == reflect.Map) {
				if !mO.stuck {
					t.Errorf("%s.Len: kind %v: model %s, not stuck", pr.name, g.Kind(), desc(mO))
				}
				continue
			}
			if g.IsValid() && g.Kind() == reflect.Pointer {
				if !mO.vErr || mO.method != "reflect.Value.Len" || mO.vKind != uint(reflect.Pointer) {
					t.Errorf("%s.Len: model %s, want reflectlite's ValueError{reflect.Value.Len, Pointer}", pr.name, desc(mO))
				}
				continue
			}
			r.cmp(pr.name+".Len", run(func() any { return g.Len() }), mO)
		}
	}
	r.finish()
	if len(r.stuckOnOK) != 0 {
		t.Errorf("model stuck where Go returns: %v", r.stuckOnOK)
	}
}

// sliceIsSortedModel is sort.SliceIsSorted (go1.26.11 sort/slice.go:52-61) over the
// reflectlite model.
func sliceIsSortedModel(x any, less func(i, j int) bool) bool {
	rv := rlm.ValueOf(x)
	n := rv.Len()
	for i := n - 1; i > 0; i-- {
		if less(i, i-1) {
			return false
		}
	}
	return true
}

// TestSliceIsSorted: sort.SliceIsSorted over the reflectlite model agrees with the real one.
func TestSliceIsSorted(t *testing.T) {
	cases := [][]int{nil, {}, {1}, {1, 2}, {2, 1}, {1, 1, 2, 3}, {1, 3, 2}, {5, 4, 3, 2, 1}}
	for _, s := range cases {
		less := func(i, j int) bool { return s[i] < s[j] }
		if g, m := sort.SliceIsSorted(s, less), sliceIsSortedModel(s, less); g != m {
			t.Errorf("SliceIsSorted(%v): Go %v, model %v", s, g, m)
		}
	}
	ss := []string{"a", "b", "b"}
	if !sliceIsSortedModel(ss, func(i, j int) bool { return ss[i] < ss[j] }) {
		t.Errorf("SliceIsSorted(%v): model false", ss)
	}
}
