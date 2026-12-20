package overlaytests

import (
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
)

// sync.Mutex under contention: every goroutine's critical section runs alone
// (a non-atomic counter loses no increment, and no two goroutines are inside at
// once), with Lock and TryLock mixed. Under the overlay, Lock's slow path,
// TryLock and Unlock's slow path are the reference implementation
// (goose/model/overlay/internal/sync/mutex.go), with gomodel's Go bodies: its
// racy reads are atomic loads, runtime_canSpin is false, runtime_nanotime 0,
// and runtime_SemacquireMutex spins.
func TestMutexContention(t *testing.T) {
	const goroutines, iters = 16, 20000
	var mu sync.Mutex
	var inside atomic.Int32
	counter := 0
	var wg sync.WaitGroup
	for g := 0; g < goroutines; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				if (g+i)%5 == 0 {
					for !mu.TryLock() {
						runtime.Gosched()
					}
				} else {
					mu.Lock()
				}
				if inside.Add(1) != 1 {
					panic("two goroutines hold the mutex")
				}
				counter++
				if i%64 == 0 {
					runtime.Gosched()
				}
				inside.Add(-1)
				mu.Unlock()
			}
		}(g)
	}
	wg.Wait()
	if counter != goroutines*iters {
		t.Fatalf("counter %d, want %d", counter, goroutines*iters)
	}
}
