package reflectcore

// The generic helpers that the primitive stubs instantiate at a dynamic
// type (TrustedCode/internal/reflectcore.lean): translated Go.

func tokOf[T any](x any) any {
	return (*T)(nil)
}

func box[T any](x any) any {
	q := new(T)
	*q = x.(T)
	return q
}

func load[T any](p any) any {
	return *p.(*T)
}

func alloc[T any](t any) any {
	return new(T)
}

func ptrTok[T any](t any) any {
	return (**T)(nil)
}

func store[T any](p any, x any) {
	if x == nil {
		var zero T
		*p.(*T) = zero
		return
	}
	*p.(*T) = x.(T)
}

func assertOk[T any](x any) bool {
	_, ok := x.(T)
	return ok
}

// makeSlice is make([]T, n, c) in any (MakeSliceAt).
func makeSlice[T any](n int, c int) any {
	return make([]T, n, c)
}

// sliceLen is len(*p) for p of type *[]T (SliceLen).
func sliceLen[T any](p any) int {
	return len(*p.(*[]T))
}

// sliceCap is cap(*p) for p of type *[]T (SliceCap).
func sliceCap[T any](p any) int {
	return cap(*p.(*[]T))
}

// sliceIndex is &(*p)[i], of type *T in any, for p of type *[]T (SliceIndex).
func sliceIndex[T any](p any, i int) any {
	return &(*p.(*[]T))[i]
}

// sliceSetLen stores (*p)[:n] into *p for p of type *[]T (SliceSetLen).
func sliceSetLen[T any](p any, n int) {
	q := p.(*[]T)
	*q = (*q)[:n]
}

// sliceGrow stores slices.Grow(*p, n) into *p for p of type *[]T, where
// len(*p)+n > cap(*p) (SliceGrow).
func sliceGrow[T any](p any, n int) {
	q := p.(*[]T)
	s := *q
	*q = append(s[:cap(s)], make([]T, n-(cap(s)-len(s)))...)[:len(s)]
}

// mapLen is len(m) for m a map[K]E in any (MapLen).
func mapLen[K comparable, E any](m any) int {
	return len(m.(map[K]E))
}

// mapEntries is the entries of m, a map[K]E in any, in the order one range
// over m produces them: keys[i], of type *K in any, and elems[i], of type *E
// in any, point to new variables holding the i'th entry's key and element
// (MapEntries).
func mapEntries[K comparable, E any](m any) (keys, elems []any) {
	for k, e := range m.(map[K]E) {
		keys = append(keys, &k)
		elems = append(elems, &e)
	}
	return keys, elems
}
