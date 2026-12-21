// The reference implementation of internal/sync.Mutex
// (goose/model/overlay/internal/sync) under contention, with the models of
// runtime_canSpin and runtime_nanotime driven at random within the values they
// allow (driven_export_test.go), so that lockSlow spins and the mutex enters
// starvation mode, whose handoff path a plain run (canSpin false, nanotime 0)
// never reaches. Run by etc/model-tests.sh with internal/sync's tests.
package sync_test

import (
	isync "internal/sync"
	"runtime"
	"sync/atomic"
	"testing"
)

func TestMutexContentionDriven(t *testing.T) {
	const goroutines, iters = 16, 20000
	var mu isync.Mutex
	var inside atomic.Int32
	counter := 0
	done := make(chan struct{})
	for g := 0; g < goroutines; g++ {
		go func(g int) {
			defer func() { done <- struct{}{} }()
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
	for g := 0; g < goroutines; g++ {
		<-done
	}
	if counter != goroutines*iters {
		t.Fatalf("counter %d, want %d", counter, goroutines*iters)
	}
	spins, handoffs := isync.Driven()
	t.Logf("runtime_canSpin true %d times; %d starvation handoffs", spins, handoffs)
	if spins == 0 || handoffs == 0 {
		t.Fatalf("not exercised: %d spins, %d handoffs", spins, handoffs)
	}
}
