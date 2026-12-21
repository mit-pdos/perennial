// The Go model of internal/sync's runtime hooks (Perennial/Code/internal/sync.toml,
// [model]), spliced into runtime.go in place of the real declarations. Each
// real one is a function with no Go body that the runtime defines by a push
// linkname (runtime/sema.go, runtime/proc.go, runtime/panic.go); the overlay
// blanks those directives, so that gc links these bodies instead.

package sync

import (
	"internal/gomodel"
	"sync/atomic"
)

// MODEL: Go's runtime_SemacquireMutex (runtime/sema.go, semacquire1) waits
// until *s > 0 and decrements it, trying first
//
//	func cansemacquire(addr *uint32) bool {
//		for {
//			v := atomic.Load(addr)
//			if v == 0 {
//				return false
//			}
//			if atomic.Cas(addr, v, v-1) {
//				return true
//			}
//		}
//	}
//
// and, while that fails, parking on a queue that runtime_Semrelease wakes (at
// its head if lifo). The model is cansemacquire's loop, retried until it
// succeeds (the same as sync's model of runtime_Semacquire): it returns
// exactly when it has decremented a positive *s, as Go's does; a model
// goroutine spinning where Go's parks is a schedule with the same results (the
// queue and lifo only order the waiters; skipframes only selects profiled
// stack frames). A goroutine that never acquires spins forever where Go's
// parks forever: spinning for parking is partial correctness, and Go's
// deadlock detector (a global deadlock becomes the fatal throw "all goroutines
// are asleep") is not modelled (docs/KNOWN_LIMITATIONS.md).
func runtime_SemacquireMutex(s *uint32, lifo bool, skipframes int) {
	for {
		v := atomic.LoadUint32(s)
		if v == 0 {
			continue
		}
		if atomic.CompareAndSwapUint32(s, v, v-1) {
			return
		}
	}
}

// MODEL: Go's runtime_Semrelease (semrelease1) atomically increments *s and
// wakes a waiter if there is one; with handoff, it passes the count to the
// first waiter directly (the waiter decrements it before any other goroutine
// can) and yields to it. The model's waiters spin, so it is the increment:
// any spinning acquirer may take the count, which includes Go's run where the
// first waiter takes it.
func runtime_Semrelease(s *uint32, handoff bool, skipframes int) {
	atomic.AddUint32(s, 1)
}

// MODEL: Go's runtime_canSpin (runtime/proc.go, sync_runtime_canSpin) reports
// whether spinning makes sense: false after 4 iterations, on one CPU, with
// GOMAXPROCS at most the number of idle and spinning Ps plus one, or with a
// non-empty local run queue. It reads scheduler state the model does not
// track, so its result is arbitrary (gomodel.Choose), which includes Go's.
func runtime_canSpin(i int) bool {
	return gomodel.Choose()
}

// MODEL: Go's runtime_doSpin (sync_runtime_doSpin) runs procyield(30): PAUSE
// instructions, with no effect on memory. The model does nothing.
func runtime_doSpin() {
}

// MODEL: Go's runtime_nanotime is the runtime's monotonic clock. Mutex uses it
// only to decide when a waiter has waited 1ms and switches the mutex to
// starvation mode. The model is an arbitrary int64 (gomodel.ChooseUint64),
// which includes every value Go's clock reads (the model does not keep the
// clock monotonic: fewer guarantees than Go's, never more).
func runtime_nanotime() int64 {
	return int64(gomodel.ChooseUint64())
}

// MODEL: Go's throw (a runtime push linkname, no Go body) prints the message
// and a stack trace and ends the program with exit status 2 (a fatal error),
// and recover cannot catch it. The model ends the process (gomodel.Exit), as
// Go's does. The reference implementation reaches it on arbitrary values of
// its racy reads (mutex.go), runs that Go does not have and that end here.
func throw(string) {
	gomodel.Exit(2)
}

// MODEL: Go's fatal (a runtime push linkname, no Go body) prints the message
// and ends the program, and recover cannot catch it. The model has no
// behaviour there (gomodel.Stuck): a verified program never calls it.
func fatal(string) {
	gomodel.Stuck()
}
