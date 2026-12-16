// The Go model of sync.Map (Perennial/Code/sync.toml, [model]), spliced into
// map.go in place of the real type and its methods, with its helpers added.
// Go's Map (go1.26.11 sync/map.go) is a noCopy and an
// internal/sync.HashTrieMap[any, any], a lock-free hash trie over unsafe
// pointers and the runtime's hash, which goose does not translate. The model
// keeps the state of a Map behind a root allocated at its first use, as Go's
// trie's root is (ht.init, internal/sync/hashtriemap.go:30-62), so that a Map
// copied after its first use shares its contents with the original, as Go's
// does (the copy holds the same root pointer). The root's head points to an
// immutable list of entries, newest first, each a key with its value or a
// deletion (a tombstone); an entry is never written after it is published by
// the compare-and-swap that makes it the head. Every access to shared mutable
// state is so an atomic operation of sync/atomic, and each method takes effect
// at one of them (its linearization point), as Go's do.
//
// The rejected alternative, a Mutex and a Go map: a lock's ownership is an
// invariant, which is not timeless, and the map's ownership must be (callers
// keep it in their own invariants).

package sync

import (
	"internal/gomodel"
	"sync/atomic"
)

// MODEL: Go's Map is
//
//	type Map struct {
//		_ noCopy
//		m isync.HashTrieMap[any, any]
//	}
//
// whose zero value is an empty map ("The zero Map is empty and ready for use",
// sync/map.go:25). The model's zero value is empty too (root nil: allocated
// empty at the first use, mapGetRoot).
// Both are structs with no exported field, and neither is comparable (the
// real HashTrieMap has fields of func type, keyHash and valEqual,
// internal/sync/hashtriemap.go:21-28; the model's blank [0]func() field does
// the same and takes no space). The fields are unexported: no other package
// sees them. Copying a Map copies its root pointer: in Go a copy made after
// the first use shares the trie with the original (both point to the same
// root; vet's copylocks reports it, noCopy), and so it does in the model, a
// copy of a zero Map being a separate empty map in both.
type Map struct {
	_    noCopy
	_    [0]func()
	root atomic.Pointer[mapRoot]
}

// mapRoot is a Map's state, allocated at its first use: the head of its list.
// Clear replaces a Map's root by a new one (Go's Clear replaces the trie's
// root, internal/sync/hashtriemap.go:522-528), which detaches that Map from
// its copies, as in Go.
type mapRoot struct {
	head atomic.Pointer[mapEntry]
}

// mapGetRoot returns m's root, allocating it if m has none yet: Go's ht.init
// (internal/sync/hashtriemap.go:30-62), which every method calls first, sets
// the root once, under initMu. The model installs a new empty root by
// compare-and-swap from nil, and if another call installed one first (root is
// never nil again: Clear stores a new root), loads that one. The root it
// allocates and does not install is garbage.
func mapGetRoot(m *Map) *mapRoot {
	nr := &mapRoot{}
	if m.root.CompareAndSwap(nil, nr) {
		return nr
	}
	return m.root.Load()
}

// mapEntry is an entry of the model's list: key's value, or, if deleted, its
// absence. It is written once, when it is allocated, before it is published.
type mapEntry struct {
	key     any
	value   any
	deleted bool
	next    *mapEntry
}

// mapCheckKey panics, as Go's Map does, if key is not hashable. Go's methods
// hash the key first, with the hasher of map[any]any's key type (initSlow,
// internal/sync/hashtriemap.go:49-52: ht.keyHash = abi.TypeOf(map[K]V).
// MapType().Hasher, K = any), whose interhash panics
// errorString("hash of unhashable type T") (runtime/alg.go:185) on a key
// whose dynamic type (or a part of it) is not comparable. An assignment to a
// map[any]any hashes the key with that same hasher, first
// (internal/runtime/maps/runtime.go:226, runtime_mapassign; a lookup in a nil
// or empty map would check the key with mapKeyError instead, whose panic
// value differs, map.go:893), so in gc the model's panic is Go's. The map is
// the call's own, so no other access races the assignment. In GooseLang the
// assignment first compares the key with itself (map.insert's
// InternalMapCheckKey), which panics on such a key, with one exception
// inherited from that rule: == stops at the first unequal field, so a struct
// key whose earlier field is a NaN and whose later field holds an unhashable
// dynamic value (struct{ F float64; X any }{NaN, []int{}}) passes the check,
// where Go's hash panics (as for a plain map[any]any assignment).
func mapCheckKey(key any) {
	probe := make(map[any]any)
	probe[key] = nil
}

// mapLookup returns the value of key in the list from e: that of the first
// entry whose key is == to key, or nil, false if it is a deletion or there is
// none. Go's lookup compares keys with == too (entry.lookup,
// internal/sync/hashtriemap.go:579-587), after their hashes: a key NaN is ==
// to no key in both, -0 and +0 are == (and hash alike) in both.
func mapLookup(e *mapEntry, key any) (any, bool) {
	for e != nil {
		if key == e.key {
			if e.deleted {
				return nil, false
			}
			return e.value, true
		}
		e = e.next
	}
	return nil, false
}

// MODEL: Go's Load (sync/map.go:47, HashTrieMap.Load,
// internal/sync/hashtriemap.go:64-82) dereferences m (ht.init), hashes the key
// (panicking on an unhashable one) and looks it up in a snapshot of the trie
// read with atomic loads. The model dereferences m first too (mapGetRoot's access
// of root: a nil m is the same nil dereference, and m's root is set up as by
// ht.init), checks the key as Go hashes
// it (mapCheckKey), and looks it up in the list it loaded, which no one
// writes: it takes effect at the load of head.
func (m *Map) Load(key any) (value any, ok bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	return mapLookup(h, key)
}

// MODEL: Go's Store (sync/map.go:52) is HashTrieMap.Swap with the result
// dropped (internal/sync/hashtriemap.go:199-202): ht.init, the hash, then the
// insert or replace under the trie node's lock, published with an atomic
// store. The model dereferences m, checks the key, and pushes an entry with
// the value by compare-and-swap of head, retried until head has not changed
// since it was read: it takes effect at the successful compare-and-swap. Its
// loop retries only when another method's compare-and-swap succeeded in
// between; where Go's writer waits on the trie node's mutex, the model's may
// retry without bound under an unfair scheduler (a divergence in termination
// only: partial correctness).
func (m *Map) Store(key, value any) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for !r.head.CompareAndSwap(h, &mapEntry{key: key, value: value, next: h}) {
		h = r.head.Load()
	}
}

// MODEL: Go's Clear (sync/map.go:57, HashTrieMap.Clear,
// internal/sync/hashtriemap.go:522-528) replaces the trie's root by an empty
// one with an atomic store (after ht.init, which only sets up the root it
// replaces); the model stores a new empty root. A copy of m that shared the
// old root keeps it, as in Go.
func (m *Map) Clear() {
	m.root.Store(&mapRoot{})
}

// MODEL: Go's LoadOrStore (sync/map.go:64, HashTrieMap.LoadOrStore,
// internal/sync/hashtriemap.go:88-165): ht.init, the hash, then the key's
// value if it has one, else an insert. The model's loop reads head, returns
// the key's value in that list if it has one (taking effect at the load), and
// otherwise pushes the entry by compare-and-swap (taking effect there), retried
// as Store's.
func (m *Map) LoadOrStore(key, value any) (actual any, loaded bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for {
		if v, ok := mapLookup(h, key); ok {
			return v, true
		}
		if r.head.CompareAndSwap(h, &mapEntry{key: key, value: value, next: h}) {
			return value, false
		}
		h = r.head.Load()
	}
}

// MODEL: Go's LoadAndDelete (sync/map.go:70, HashTrieMap.LoadAndDelete,
// internal/sync/hashtriemap.go:309-356): ht.init, the hash, then nil, false if
// the key has no value, else its removal. The model's loop reads head, returns
// nil, false if the key has no value in that list (taking effect at the load),
// and otherwise pushes a deletion by compare-and-swap (taking effect there),
// retried as Store's.
func (m *Map) LoadAndDelete(key any) (value any, loaded bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for {
		v, ok := mapLookup(h, key)
		if !ok {
			return nil, false
		}
		if r.head.CompareAndSwap(h, &mapEntry{key: key, deleted: true, next: h}) {
			return v, true
		}
		h = r.head.Load()
	}
}

// MODEL: Go's Delete (sync/map.go:76) is LoadAndDelete with the result dropped
// (internal/sync/hashtriemap.go:359-361); deleting an absent key does nothing.
// The model pushes a deletion by compare-and-swap whether or not the key has a
// value, which leaves an absent key absent: the same contents. It takes effect
// at the successful compare-and-swap, retried as Store's.
func (m *Map) Delete(key any) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for !r.head.CompareAndSwap(h, &mapEntry{key: key, deleted: true, next: h}) {
		h = r.head.Load()
	}
}

// MODEL: Go's Swap (sync/map.go:82, HashTrieMap.Swap,
// internal/sync/hashtriemap.go:205-277): ht.init, the hash, then the insert or
// replace, returning the previous value. The model's loop reads head, looks
// the key up in that list, and pushes the entry by compare-and-swap, returning
// what it looked up if the compare-and-swap succeeds (head unchanged since the
// load, so the lookup is of the list it replaced: it takes effect there).
func (m *Map) Swap(key, value any) (previous any, loaded bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for {
		v, ok := mapLookup(h, key)
		if r.head.CompareAndSwap(h, &mapEntry{key: key, value: value, next: h}) {
			return v, ok
		}
		h = r.head.Load()
	}
}

// MODEL: Go's CompareAndSwap (sync/map.go:89, HashTrieMap.CompareAndSwap,
// internal/sync/hashtriemap.go:280-306): ht.init, the hash, then, if the key
// has a value, compares it with old (valEqual, the Equal of map[any]any's
// element type any: efaceeq, which panics "comparing uncomparable type T" if
// both have that same uncomparable dynamic type, runtime/alg.go) and, if they
// are equal, replaces it by new; false without comparing if the key has no
// value. The model's loop reads head, returns false if the key has no value
// in that list or it is != old (the same comparison: Go's == of interfaces is
// efaceeq too, same operand order; taking effect at the load), and otherwise
// pushes the entry by compare-and-swap (taking effect there), retried as
// Store's.
func (m *Map) CompareAndSwap(key, old, new any) (swapped bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for {
		v, ok := mapLookup(h, key)
		if !ok || v != old {
			return false
		}
		if r.head.CompareAndSwap(h, &mapEntry{key: key, value: new, next: h}) {
			return true
		}
		h = r.head.Load()
	}
}

// MODEL: Go's CompareAndDelete (sync/map.go:98, HashTrieMap.CompareAndDelete,
// internal/sync/hashtriemap.go:368-423): as CompareAndSwap, but the equal value
// is removed (entry.compareAndDelete compares with valEqual). The model pushes
// a deletion in place of the new entry.
func (m *Map) CompareAndDelete(key, old any) (deleted bool) {
	r := mapGetRoot(m)
	h := r.head.Load()
	mapCheckKey(key)
	for {
		v, ok := mapLookup(h, key)
		if !ok || v != old {
			return false
		}
		if r.head.CompareAndSwap(h, &mapEntry{key: key, deleted: true, next: h}) {
			return true
		}
		h = r.head.Load()
	}
}

// MODEL: Go's Range (sync/map.go:113, HashTrieMap.Range and iter,
// internal/sync/hashtriemap.go:493-520) dereferences m, takes the trie's root
// once and walks it, loading each slot when it reaches it, calling f on each
// entry it finds, until f returns false. Its documented contract
// (sync/map.go:105-109): "no key will be visited more than once, but if the
// value for any key is stored or deleted concurrently (including by f), Range
// may reflect any mapping for that key from any point during the Range call".
// A key present when Range starts and not stored or deleted during it is
// visited, with that value: its entry stays reachable in Go's trie (expand
// moves an entry under a new indirect node, delete prunes only empty nodes),
// and Clear replaces the root, which Range read once. The order is the trie's
// (hash) order, which the model leaves free.
//
// The model has every such behaviour. It reads its root once (Clear stores a
// fresh root, so Range keeps walking the old one, as Go's) and h0, the head at
// the start, and collects pending, h0's contents: each key's newest entry at
// h0 that is not a deletion, whose value is the key's mapping at the start of
// the call. Then, until f returns false, each step re-loads the head, adds the
// entries stored since the last step to newer (and their deletions to
// deletedNewer), and visits, among the keys not yet visited:
//   - when gomodel.Choose says so, an entry of newer that gomodel.ChooseUint64
//     picks, if it is not a deletion (a mapping from during the call);
//   - else an entry of pending that gomodel.ChooseUint64 picks (any order),
//     which leaves pending. If its key was deleted during the call (a deletion
//     in deletedNewer), Go may skip it, and it is visited only when
//     gomodel.Choose says so; otherwise the key has been present since the
//     start, and it is visited with its value at the start;
// and Range ends when pending is empty and no entry of newer is visited. So
// every key present throughout is visited, at most once. Visited keys are kept by key
// (hashable: mapCheckKey) and, for a key not equal to itself (a NaN, which is
// in no map, whose every entry is a separate key as in Go, never deleted), by
// entry. In Go (gomodel.Choose false, gomodel.ChooseUint64 0) it visits the keys of h0
// not deleted during the call, with their values at the start.
func (m *Map) Range(f func(key, value any) bool) {
	r := mapGetRoot(m)
	h0 := r.head.Load()
	seenKey := make(map[any]bool)
	seenEntry := make(map[*mapEntry]bool)
	seen := func(e *mapEntry) bool {
		if e.key == e.key {
			return seenKey[e.key]
		}
		return seenEntry[e]
	}
	var pending []*mapEntry
	shadow := make(map[any]bool)
	for e := h0; e != nil; e = e.next {
		if e.key == e.key {
			if shadow[e.key] {
				continue
			}
			shadow[e.key] = true
		}
		if !e.deleted {
			pending = append(pending, e)
		}
	}
	var newer []*mapEntry
	deletedNewer := make(map[any]bool)
	last := h0
	for {
		h := r.head.Load()
		var added []*mapEntry
		for e := h; e != last; e = e.next {
			added = append(added, e)
			if e.deleted && e.key == e.key {
				deletedNewer[e.key] = true
			}
		}
		newer = append(newer, added...)
		last = h
		var visit *mapEntry
		if len(newer) > 0 && gomodel.Choose() {
			e := newer[gomodel.ChooseUint64()%uint64(len(newer))]
			if !e.deleted && !seen(e) {
				visit = e
			}
		}
		for visit == nil && len(pending) > 0 {
			i := gomodel.ChooseUint64() % uint64(len(pending))
			e := pending[i]
			pending[i] = pending[len(pending)-1]
			pending = pending[:len(pending)-1]
			if seen(e) {
				continue
			}
			if e.key == e.key && deletedNewer[e.key] && !gomodel.Choose() {
				continue
			}
			visit = e
		}
		if visit == nil {
			return
		}
		if visit.key == visit.key {
			seenKey[visit.key] = true
		} else {
			seenEntry[visit] = true
		}
		if !f(visit.key, visit.value) {
			return
		}
	}
}
