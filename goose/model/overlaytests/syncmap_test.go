package overlaytests

import (
	"math"
	"math/rand"
	"sync"
	"testing"
)

// sync.Map's model (goose/model/overlay/sync/map.go) against a reference
// map[any]any: random sequences of Load, Store, Delete, LoadOrStore,
// LoadAndDelete, Swap, CompareAndSwap, CompareAndDelete, Clear and Range agree with it, on keys of several
// dynamic types (strings, ints, a float, nil). Run against the real sync.Map
// (go test) and against the model (etc/model-tests.sh), the two agree on every
// result.
func TestSyncMapSequential(t *testing.T) {
	keys := []any{"a", "b", "", 1, 2, int64(1), 1.5, nil, struct{ x int }{3}}
	vals := []any{nil, "v", 7, []int{1}, map[string]int{}}
	for seed := int64(0); seed < 200; seed++ {
		r := rand.New(rand.NewSource(seed))
		var m sync.Map
		ref := map[any]any{}
		for i := 0; i < 300; i++ {
			k := keys[r.Intn(len(keys))]
			v := vals[r.Intn(len(vals))]
			switch r.Intn(11) {
			case 0, 1:
				got, ok := m.Load(k)
				want, wok := ref[k]
				if ok != wok || !same(got, want) {
					t.Fatalf("seed %d: Load(%v) = %v, %v; want %v, %v", seed, k, got, ok, want, wok)
				}
			case 2:
				m.Store(k, v)
				ref[k] = v
			case 3:
				m.Delete(k)
				delete(ref, k)
			case 4:
				got, loaded := m.LoadOrStore(k, v)
				want, wok := ref[k]
				if !wok {
					want = v
					ref[k] = v
				}
				if loaded != wok || !same(got, want) {
					t.Fatalf("seed %d: LoadOrStore(%v) = %v, %v; want %v, %v", seed, k, got, loaded, want, wok)
				}
			case 5:
				got, loaded := m.LoadAndDelete(k)
				want, wok := ref[k]
				delete(ref, k)
				if loaded != wok || !same(got, want) {
					t.Fatalf("seed %d: LoadAndDelete(%v) = %v, %v; want %v, %v", seed, k, got, loaded, want, wok)
				}
			case 6:
				got, loaded := m.Swap(k, v)
				want, wok := ref[k]
				ref[k] = v
				if loaded != wok || !same(got, want) {
					t.Fatalf("seed %d: Swap(%v) = %v, %v; want %v, %v", seed, k, got, loaded, want, wok)
				}
			case 7:
				if r.Intn(20) == 0 {
					m.Clear()
					clear(ref)
				}
			case 9:
				old := vals[r.Intn(2)] // nil or "v": comparable
				got := m.CompareAndSwap(k, old, v)
				want, wok := ref[k]
				w := wok && same(want, old) && !uncomparable(want)
				if w {
					ref[k] = v
				}
				if got != w {
					t.Fatalf("seed %d: CompareAndSwap(%v, %v) = %v; want %v", seed, k, old, got, w)
				}
			case 10:
				old := vals[r.Intn(2)]
				got := m.CompareAndDelete(k, old)
				want, wok := ref[k]
				w := wok && same(want, old) && !uncomparable(want)
				if w {
					delete(ref, k)
				}
				if got != w {
					t.Fatalf("seed %d: CompareAndDelete(%v, %v) = %v; want %v", seed, k, old, got, w)
				}
			case 8:
				seen := map[any]bool{}
				m.Range(func(k, v any) bool {
					if seen[k] {
						t.Fatalf("seed %d: Range visits %v twice", seed, k)
					}
					seen[k] = true
					if want, ok := ref[k]; !ok || !same(v, want) {
						t.Fatalf("seed %d: Range visits %v: %v; want %v, %v", seed, k, v, want, ok)
					}
					return true
				})
				if len(seen) != len(ref) {
					t.Fatalf("seed %d: Range visits %d keys; want %d", seed, len(seen), len(ref))
				}
			}
		}
	}
}

// same compares values that may not be comparable by identity of kind only
// where == would panic (the values above: a []int, a map).
func same(a, b any) bool {
	switch a.(type) {
	case []int, map[string]int:
		switch b.(type) {
		case []int, map[string]int:
			return true
		}
		return false
	}
	switch b.(type) {
	case []int, map[string]int:
		return false
	}
	return a == b
}

func uncomparable(a any) bool {
	switch a.(type) {
	case []int, map[string]int:
		return true
	}
	return false
}

// CompareAndSwap and CompareAndDelete compare the key's value with old only if
// it has one, and panic as == does when both have one uncomparable type.
func TestSyncMapCompareUncomparable(t *testing.T) {
	var m sync.Map
	if m.CompareAndSwap("k", []int{1}, 1) || m.CompareAndDelete("k", []int{1}) {
		t.Fatal("compare succeeded on an absent key")
	}
	m.Store("k", []int{1})
	if m.CompareAndSwap("k", "x", 1) {
		t.Fatal("CompareAndSwap of another type succeeded")
	}
	for name, f := range map[string]func(){
		"CompareAndSwap":   func() { m.CompareAndSwap("k", []int{1}, 1) },
		"CompareAndDelete": func() { m.CompareAndDelete("k", []int{1}) },
	} {
		func() {
			defer func() {
				r := recover()
				err, ok := r.(error)
				if want := "runtime error: comparing uncomparable type []int"; !ok || err.Error() != want {
					t.Errorf("%s: recovered %v; want %q", name, r, want)
				}
			}()
			f()
		}()
	}
}

// Range stops when f returns false.
func TestSyncMapRangeStops(t *testing.T) {
	var m sync.Map
	for i := 0; i < 10; i++ {
		m.Store(i, i)
	}
	n := 0
	m.Range(func(k, v any) bool { n++; return n < 3 })
	if n != 3 {
		t.Fatalf("Range called f %d times; want 3", n)
	}
}

// A NaN key is == to no key: Load never finds it, each Store of one adds an
// entry that Range visits, and Delete does not remove it, in Go's Map as in
// the model (whose lookups compare keys with ==, as Go's after the hash).
func TestSyncMapNaN(t *testing.T) {
	var m sync.Map
	nan := math.NaN()
	m.Store(nan, 1)
	m.Store(nan, 2)
	if _, ok := m.Load(nan); ok {
		t.Fatal("Load(NaN) found a value")
	}
	m.Delete(nan)
	n := 0
	m.Range(func(k, v any) bool { n++; return true })
	if n != 2 {
		t.Fatalf("Range visits %d NaN keys; want 2", n)
	}
	// -0 and +0 are one key
	m.Store(math.Copysign(0, -1), "neg")
	if v, ok := m.Load(0.0); !ok || v != "neg" {
		t.Fatalf("Load(+0) = %v, %v; want neg, true", v, ok)
	}
}

// Every method that takes a key panics on an unhashable one, with Go's
// message, whether or not the map is empty; a nil *Map is a nil dereference
// before the key is looked at.
func TestSyncMapUnhashable(t *testing.T) {
	check := func(name string, f func(), want string) {
		t.Helper()
		defer func() {
			r := recover()
			err, ok := r.(error)
			if !ok || err.Error() != want {
				t.Errorf("%s: recovered %v; want the runtime error %q", name, r, want)
			}
		}()
		f()
	}
	const unhashable = "hash of unhashable type []int"
	const nilDeref = "runtime error: invalid memory address or nil pointer dereference"
	for _, full := range []bool{false, true} {
		var m sync.Map
		if full {
			m.Store("a", 1)
		}
		k := []int{1}
		check("Load", func() { m.Load(k) }, "runtime error: "+unhashable)
		check("Store", func() { m.Store(k, 1) }, "runtime error: "+unhashable)
		check("Delete", func() { m.Delete(k) }, "runtime error: "+unhashable)
		check("LoadOrStore", func() { m.LoadOrStore(k, 1) }, "runtime error: "+unhashable)
		check("LoadAndDelete", func() { m.LoadAndDelete(k) }, "runtime error: "+unhashable)
		check("Swap", func() { m.Swap(k, 1) }, "runtime error: "+unhashable)
		check("CompareAndSwap", func() { m.CompareAndSwap(k, 1, 2) }, "runtime error: "+unhashable)
		check("CompareAndDelete", func() { m.CompareAndDelete(k, 1) }, "runtime error: "+unhashable)
	}
	var np *sync.Map
	k := []int{1}
	check("nil Load", func() { np.Load(k) }, nilDeref)
	check("nil Store", func() { np.Store(k, 1) }, nilDeref)
	check("nil Delete", func() { np.Delete(k) }, nilDeref)
	check("nil Range", func() { np.Range(func(k, v any) bool { return true }) }, nilDeref)
	check("nil Clear", func() { np.Clear() }, nilDeref)
}

// Concurrent Stores, Loads and Deletes of disjoint keys: each goroutine sees
// its own writes (each operation is atomic), and the final contents are the
// last writes.
func TestSyncMapConcurrent(t *testing.T) {
	const goroutines, iters = 8, 2000
	var m sync.Map
	var wg sync.WaitGroup
	for g := 0; g < goroutines; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				k := [2]int{g, i % 16}
				m.Store(k, i)
				if v, ok := m.Load(k); !ok || v != i {
					panic("lost a write")
				}
				if i%3 == 0 {
					m.Delete(k)
					if _, ok := m.Load(k); ok {
						panic("lost a delete")
					}
				}
			}
		}(g)
	}
	wg.Wait()
	for g := 0; g < goroutines; g++ {
		for j := 0; j < 16; j++ {
			last := iters - 16 + j
			v, ok := m.Load([2]int{g, j})
			if last%3 == 0 {
				if ok {
					t.Fatalf("key %v: %v, want deleted", [2]int{g, j}, v)
				}
			} else if !ok || v != last {
				t.Fatalf("key %v: %v, %v; want %d", [2]int{g, j}, v, ok, last)
			}
		}
	}
}

// A Map copied after its first use shares its contents with the original
// (Go's copy holds the same trie root; the model's the same root): a store
// through either is seen through the other, including a new key, while Clear
// gives only the cleared Map a new root. A copy of a Map never used is a
// separate empty map. (go vet's copylocks reports these copies; the test
// copies through a pointer dereference, *p, which it does not follow.)
func TestSyncMapCopy(t *testing.T) {
	copyOf := func(p *sync.Map) sync.Map { return *p }

	var m sync.Map
	m.Store(1, 1)
	m2 := copyOf(&m)
	m2.Store(1, 2)
	if v, _ := m.Load(1); v != 2 {
		t.Fatalf("copy after use: m.Load(1) = %v, want 2 (shared)", v)
	}
	m2.Store(3, 3)
	if v, ok := m.Load(3); !ok || v != 3 {
		t.Fatalf("copy after use: m.Load(3) = %v, %v, want 3, true (a new key, shared)", v, ok)
	}
	m.Delete(1)
	if _, ok := m2.Load(1); ok {
		t.Fatalf("copy after use: m2.Load(1) after m.Delete(1) found a value")
	}
	m2.Clear()
	if v, ok := m.Load(3); !ok || v != 3 {
		t.Fatalf("m2.Clear(): m.Load(3) = %v, %v, want 3, true (only m2 cleared)", v, ok)
	}
	if _, ok := m2.Load(3); ok {
		t.Fatalf("m2.Clear(): m2.Load(3) found a value")
	}
	m2.Store(4, 4)
	if _, ok := m.Load(4); ok {
		t.Fatalf("after m2.Clear(): m.Load(4) found m2's key (m2 detached)")
	}

	// a Load is a first use too (ht.init)
	var l sync.Map
	l.Load(0)
	l2 := copyOf(&l)
	l2.Store(5, 5)
	if v, ok := l.Load(5); !ok || v != 5 {
		t.Fatalf("copy after a Load: l.Load(5) = %v, %v, want 5, true (shared)", v, ok)
	}

	// a copy of a zero Map is separate
	var z sync.Map
	z2 := copyOf(&z)
	z2.Store(6, 6)
	if _, ok := z.Load(6); ok {
		t.Fatalf("copy of a zero Map: z.Load(6) found z2's key")
	}
}

// Range while f stores (coordinator-E's counterexample on perennial#749): f's
// first call stores keys 100-199. Go may or may not visit them (sync/map.go:105-109),
// so a program that panics on a visited key >= 100 may panic in Go; the model
// must allow both (it visits a key stored during Range when gomodel.Choose says so).
// What both Go and the model guarantee: each of the 16 keys present at the start
// and not changed is visited once, with its value; a visited new key has its
// stored value; no key is visited twice.
func TestSyncMapRangeConcurrentStores(t *testing.T) {
	var m sync.Map
	for i := 0; i < 16; i++ {
		m.Store(i, i*10)
	}
	seen := map[int]bool{}
	first := true
	m.Range(func(k, v any) bool {
		if first {
			first = false
			for j := 100; j < 200; j++ {
				m.Store(j, j*10)
			}
		}
		ki := k.(int)
		if seen[ki] {
			t.Fatalf("Range visits %d twice", ki)
		}
		seen[ki] = true
		if v.(int) != ki*10 {
			t.Fatalf("Range visits %d with %v; want %d", ki, v, ki*10)
		}
		return true
	})
	for i := 0; i < 16; i++ {
		if !seen[i] {
			t.Fatalf("Range did not visit %d", i)
		}
	}
}
