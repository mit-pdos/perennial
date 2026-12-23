package semantics

import "testing"

func TestInterfaceCompareUncomparable(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Fatal("comparing two interfaces that hold an uncomparable struct did not panic")
		}
	}()
	interfaceCompareUncomparable()
}
