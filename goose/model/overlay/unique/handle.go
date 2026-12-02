// The Go model of unique.Make (Perennial/Code/unique.toml, [model]), spliced
// into handle.go in place of the real declaration. Handle and Handle.Value are
// the real ones, translated.

package unique

import (
	"internal/gomodel"
	"sync"
)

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
//   - Go hashes value (the type's hash function) and panics, with a runtime
//     error, if an interface in it (at any depth reached without an
//     indirection) holds a dynamic type that is not comparable. The model
//     first compares value with itself and is stuck (gomodel.Stuck) unless
//     it is equal to itself. If it is, every comparison in it was made (a
//     struct's or an array's == stops only at an unequal element), so no
//     interface in it holds an incomparable dynamic type and Go's hash does
//     not panic; and the search's comparisons cannot panic: every element of
//     the table of the same type T passed the same check. Where the check
//     fails, Go either panics (an incomparable dynamic type, which value ==
//     value may not reach: it stops at a NaN before it) or, for a value
//     holding a float NaN (at any depth), returns a new handle (its map never
//     finds such a key); the model has no behaviour there. Where value ==
//     value itself panics (in GooseLang: is stuck), Go's hash panics too.
//   - Make is safe for concurrent use in both: the model serializes the calls
//     on modelMu, an interleaving of Go's lock-free map operations.
func Make[T comparable](value T) Handle[T] {
	if value != value {
		gomodel.Stuck()
	}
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
