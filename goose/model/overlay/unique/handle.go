// The Go model of unique.Make (Perennial/Code/unique.toml, [model]), spliced
// into handle.go in place of the real declaration. Handle and Handle.Value are
// the real ones, translated.

package unique

import "sync"

// modelMu protects modelHandles.
var modelMu sync.Mutex

// modelHandles holds the canonical pointer of every value Make has been
// given: an element is a *T for the T of the Make call that added it.
var modelHandles []any

// MODEL: Go's Make keeps, per type T (one HashTrieMap per *abi.Type, in
// uniqueMaps), a concurrent map from values to weak pointers to canonical
// copies of them (canonMap, clone, the runtime's weak pointers and cleanups),
// and returns a handle holding the canonical pointer of value: the one already
// in the map for a value == to value, else a new one, which it inserts. For a
// zero-size T it returns a pointer to the package variable zero without a map.
// None of that is translatable (abi.Type, unsafe, weak pointers, runtime
// cleanups), so the model keeps one table, never cleared, of the canonical
// pointers of every type, under a mutex, and searches it for an element of
// type *T pointing to a value == to value: the type assertion e.(*T) keys the
// search by T as Go's per-type maps do. It has Go's behaviours:
//   - Handles of equal values are equal and handles of unequal values are
//     not, in Go and in the model alike, as long as both handles are
//     reachable. Go's map drops an entry (its cleanup, run by the GC) only
//     once no handle holding its pointer is reachable; a later Make of an
//     equal value then gets a new pointer, which no reachable handle can be
//     compared with, so that difference is not observable (pointers are
//     compared only for equality: the semantics has no conversion of a
//     pointer to uintptr). The model keeping every entry is the schedule
//     where the GC never runs.
//   - Value is *h.value in both. Go stores a clone of value (clone copies the
//     bytes of its strings, so that the map does not keep alive a larger
//     string value was cut from, nor share bytes that unsafe.String made a
//     string of, and its caller may change later): equal to value, and in
//     the semantics a string is an immutable value (it has no unsafe.String,
//     and no other way to change a string's bytes), so the clone is
//     indistinguishable from value.
//   - A zero-size T: all its values are equal, and Go returns one pointer for
//     them all (&zero), the model one per type (the first Make's).
//   - Values that == does not compare equal to themselves (a float NaN, at any
//     depth): Go's map never finds such a key and inserts a new entry, the
//     model's search never matches it and appends one: a new handle at every
//     call in both.
//   - Go panics (a runtime error, "hash of unhashable type") hashing a value
//     whose == panics: an interface (at any depth) holding a dynamic type that
//     is not comparable. The model's first statement compares value with
//     itself, which panics for exactly those values (Go's == panics on them,
//     "comparing uncomparable type"), before it takes the mutex. In GooseLang
//     such a comparison is stuck (no rule steps CheckComparable at a type that
//     is not comparable), which is less defined than Go's panic. The search's
//     comparisons cannot panic: value is comparable, and so is every element's
//     value of the same type T (each passed the same check).
//   - Make is safe for concurrent use in both: the model serializes the calls
//     on modelMu, an interleaving of Go's lock-free map operations.
func Make[T comparable](value T) Handle[T] {
	_ = value == value
	modelMu.Lock()
	for _, e := range modelHandles {
		if p, ok := e.(*T); ok && *p == value {
			modelMu.Unlock()
			return Handle[T]{p}
		}
	}
	p := new(T)
	*p = value
	modelHandles = append(modelHandles, p)
	modelMu.Unlock()
	return Handle[T]{p}
}
