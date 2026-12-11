package semantics

func IterateMapKeys(m map[uint64]uint64) uint64 {
	var sum uint64
	for k := range m {
		sum = sum + k
	}
	return sum
}

func IterateMapValues(m map[uint64]uint64) uint64 {
	var sum uint64
	for _, v := range m {
		sum = sum + v
	}
	return sum
}

func testIterateMap() bool {
	var ok = true

	// make a map with some things in it
	m := make(map[uint64]uint64)
	m[0] = 1
	m[1] = 2
	m[3] = 4

	// iterate keys
	ok = ok && (IterateMapKeys(m) == 4)

	// iterate values
	ok = ok && (IterateMapValues(m) == 7)

	return ok
}

func testMapSize() bool {
	var ok = true

	m := make(map[uint64]uint64)
	ok = ok && (uint64(len(m)) == 0)

	m[0] = 1
	m[1] = 2
	m[3] = 4
	ok = ok && (uint64(len(m)) == 3)

	return ok
}

func testMapLiteralStructKey() bool {
	var ok = true
	m := map[TwoInts]uint64{
		{x: 1, y: 2}: 10,
		{y: 4}:       20,
		{3, 4}:       30,
		{}:           40,
	}
	ok = ok && (m[TwoInts{x: 1, y: 2}] == 10)
	ok = ok && (m[TwoInts{x: 0, y: 4}] == 20)
	ok = ok && (m[TwoInts{x: 3, y: 4}] == 30)
	ok = ok && (m[TwoInts{x: 0, y: 0}] == 40)
	v, found := m[TwoInts{x: 9, y: 9}]
	ok = ok && !found && v == 0
	return ok
}

func mapLitOrderStep(seq *uint64, v uint64) uint64 {
	*seq = *seq*10 + v
	return v
}

func testMapLiteralEvalOrder() bool {
	var ok = true
	var seq uint64
	m := map[TwoInts]TwoInts{
		{x: mapLitOrderStep(&seq, 1), y: mapLitOrderStep(&seq, 2)}: {x: mapLitOrderStep(&seq, 3), y: mapLitOrderStep(&seq, 4)},
		{5, 6}: {7, 8},
	}
	ok = ok && seq == 1234
	ok = ok && (m[TwoInts{x: 1, y: 2}] == TwoInts{x: 3, y: 4})
	ok = ok && (m[TwoInts{x: 5, y: 6}] == TwoInts{x: 7, y: 8})

	mPtr := map[*TwoInts]uint64{
		{x: 10, y: 20}: 42,
	}
	ok = ok && len(mPtr) == 1
	for k, v := range mPtr {
		ok = ok && k.x == 10 && k.y == 20 && v == 42
	}
	return ok
}
