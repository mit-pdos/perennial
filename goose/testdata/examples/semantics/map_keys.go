package semantics

type mapKeyStruct struct {
	f float64
	v any
}

type mapKeyArray struct{ parts [2]any }

type mapKeyBlank struct {
	_ any
	x int
}

// A map operation panics if a part of its key cannot be hashed, whatever the other parts are. The
// functions below panic for v = []int{}, also when nan is a NaN, at which == would stop; for a
// hashable v they return true.

func mapKeyInsertArray(nan float64, v any) bool {
	m := make(map[[2]any]int)
	m[[2]any{nan, v}] = 1
	return len(m) == 1
}

func mapKeyInsertAnyArray(nan float64, v any) bool {
	m := make(map[any]int)
	m[[2]any{nan, v}] = 1
	return len(m) == 1
}

func mapKeyInsertArrayField(nan float64, v any) bool {
	m := make(map[mapKeyArray]int)
	m[mapKeyArray{[2]any{nan, v}}] = 1
	return len(m) == 1
}

func mapKeyInsertStruct(nan float64, v any) bool {
	m := make(map[mapKeyStruct]int)
	m[mapKeyStruct{nan, v}] = 1
	return len(m) == 1
}

func mapKeyInsertAnyStruct(nan float64, v any) bool {
	m := make(map[any]int)
	m[mapKeyStruct{nan, v}] = 1
	return len(m) == 1
}

func mapKeyLookupNil(nan float64, v any) bool {
	var m map[[2]any]int
	_, ok := m[[2]any{nan, v}]
	return !ok
}

func mapKeyDeleteNil(nan float64, v any) bool {
	var m map[[2]any]int
	delete(m, [2]any{nan, v})
	return m == nil
}

func mapKeyLookupEmpty(nan float64, v any) bool {
	m := make(map[[2]any]int)
	_, ok := m[[2]any{nan, v}]
	return !ok
}

func mapKeyDeleteEmpty(nan float64, v any) bool {
	m := make(map[[2]any]int)
	delete(m, [2]any{nan, v})
	return len(m) == 0
}

// mapKeyInsertAny panics if k's type is not comparable, even an array type of length 0.
func mapKeyInsertAny(k any) bool {
	m := make(map[any]int)
	m[k] = 1
	return len(m) == 1
}

func testMapKeyParts() bool {
	return mapKeyInsertArray(1.5, uint64(1)) && mapKeyInsertAnyArray(1.5, "x") &&
		mapKeyInsertArrayField(1.5, nil) && mapKeyInsertStruct(1.5, mapKeyStruct{2.5, uint64(1)}) &&
		mapKeyInsertAnyStruct(1.5, [0]any{})
}

func testMapKeyMissing() bool {
	return mapKeyLookupNil(1.5, "x") && mapKeyDeleteNil(1.5, "x") &&
		mapKeyLookupEmpty(1.5, "x") && mapKeyDeleteEmpty(1.5, "x")
}

// the value given to a blank field is not part of the key
func testMapKeyBlankField() bool {
	m := make(map[mapKeyBlank]int)
	m[mapKeyBlank{[]int{}, 1}] = 1
	return len(m) == 1
}
