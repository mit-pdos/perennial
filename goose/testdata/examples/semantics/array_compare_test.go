package semantics

import "testing"

func TestArrayCompareUncomparable(t *testing.T) {
	for name, f := range map[string]func() bool{
		"arrayCompareUncomparableElem":      arrayCompareUncomparableElem,
		"interfaceCompareUncomparableArray": interfaceCompareUncomparableArray,
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%s did not panic", name)
				}
			}()
			f()
		}()
	}
}
