// Why the reference implementation of internal/sync.Mutex reads state with an
// atomic load after runtime_SemacquireMutex, not with an arbitrary value
// (goose/model/overlay/internal/sync/mutex.go, its file comment): with that read
// arbitrary, two goroutines hold the mutex at once. etc/model-tests.sh runs this
// test with internal/sync's tests, under the overlay, with that read of
// mutex.go replaced by row4Read (row4_export_test.go): a value the test
// chooses, as gomodel's arbitrary value may be.
package sync_test

import (
	isync "internal/sync"
	"sync/atomic"
	"testing"
	"time"
)

// G2 waits on the semaphore; the holder (main) unlocks, which wakes G2 in
// normal mode (state mutexWoken, sema 1), and locks again through lockSlow
// (state mutexWoken|mutexLocked) before G2's read, which returns
// mutexStarving|1<<mutexWaiterShift: G2 takes the starvation handoff
// (AddInt32 and return, without a compare-and-swap) and returns from Lock
// while main holds the mutex. Go's read cannot return that value: the
// unlocker's writes happen before it through the semaphore, and no goroutine
// set mutexStarving.
func TestRow4ArbitraryBreaksExclusion(t *testing.T) {
	var m isync.Mutex
	relocked := make(chan struct{})
	isync.Row4Read = func(m *isync.Mutex) int32 {
		<-relocked
		return isync.MutexStarving | 1<<isync.MutexWaiterShift
	}
	m.Lock() // the fast path
	var holders atomic.Int32
	holders.Add(1)
	acquired := make(chan int32)
	go func() { // G2
		m.Lock()
		acquired <- holders.Add(1)
	}()
	// G2 has registered as a waiter (state mutexLocked plus one waiter)
	for isync.State(&m) != isync.MutexLocked|1<<isync.MutexWaiterShift {
		time.Sleep(time.Millisecond)
	}
	holders.Add(-1)
	m.Unlock()
	if s := isync.State(&m); s&isync.MutexWoken == 0 {
		t.Fatalf("Unlock did not wake G2: state %d", s)
	}
	m.Lock() // through lockSlow: the state has mutexWoken, not 0
	holders.Add(1)
	close(relocked)
	if n := <-acquired; n != 2 {
		t.Fatalf("expected both goroutines to hold the mutex; holders %d", n)
	}
	t.Logf("two holders; state %d", isync.State(&m))
}
