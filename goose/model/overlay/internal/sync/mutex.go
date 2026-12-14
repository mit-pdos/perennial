// The Go reference implementation of internal/sync's Mutex
// (Perennial/Code/internal/sync.toml, [model]), spliced into mutex.go in place
// of the real TryLock, lockSlow and unlockSlow. Everything else of mutex.go is
// the real code, translated: the type Mutex, its constants, Lock (the
// compare-and-swap fast path, then lockSlow) and Unlock (the atomic add, then
// unlockSlow). The runtime hooks are in runtime.go.
//
// The three functions here are go1.26.11's, verbatim, except their plain
// (non-atomic) reads of m.state, each marked REFERENCE: below. Every write to
// m.state is atomic: Lock's and TryLock's CompareAndSwapInt32, lockSlow's
// CompareAndSwapInt32 (spinning, and registering or acquiring) and
// AddInt32 (the starvation handoff), Unlock's AddInt32 and unlockSlow's
// CompareAndSwapInt32 (besides the plain stores that make or copy a Mutex
// before it is shared). So the plain reads race with those writes, and the
// sequentially consistent semantics does not model a racy read. mutex.go has
// seven plain reads of m.state:
//
//	row  where                                    here
//	1    TryLock: old := m.state                  racyState(m)
//	2    lockSlow, on entry: old := m.state       racyState(m)
//	3    lockSlow, after runtime_doSpin           racyState(m)
//	4    lockSlow, after runtime_SemacquireMutex  atomic.LoadInt32(&m.state)
//	5    lockSlow, after a failed CAS             racyState(m)
//	6    unlockSlow, after a failed CAS           racyState(m)
//	7    Unlock: _ = m.state under race.Enabled   unchanged (race.Enabled is
//	                                              the constant false: dead)
//
// Rows 1, 2, 3, 5 and 6 are an arbitrary int32 (racyState). The Go memory
// model (https://go.dev/ref/mem, "Implementation Restrictions for Programs
// Containing Data Races") lets a racy read of a word-sized location return the
// value of some write to it (no out-of-thin-air values, no tearing); an
// arbitrary value includes every such value, so each of Go's runs of these
// reads is a run of the reference implementation: it has at least Go's
// behaviours. What the code does with the value is safe whatever it is: a
// compare-and-swap against it fails unless it is current; TryLock returns
// false; unlockSlow returns without waking a waiter (a lost wakeup: liveness
// only, which partial correctness does not claim); and lockSlow's
// throw("sync: inconsistent mutex state"), which a value without mutexWoken
// reaches when the goroutine set it, ends the process (throw's model,
// runtime.go), as Go's throw does.
//
// Row 4 is an atomic load. An arbitrary value is too weak there: the code
// takes the starvation handoff (an AddInt32 and return, without a
// compare-and-swap) if the value has mutexStarving, so a spurious
// mutexStarving lets two goroutines hold the mutex
// (goose/model/overlaytests/testdata/row4, TestRow4ArbitraryBreaksExclusion,
// run by etc/model-tests.sh). Go's correctness rests on the read seeing the
// unlocker's writes, which happen before it through the semaphore. The claim
// for row 4 is that the real read returns what an atomic load does, on the
// claimed target only, linux/amd64 (x86-64), the platform of the model
// (goose's gcSizes):
//   - every write to m.state is a LOCK-prefixed instruction (LOCK CMPXCHGL,
//     LOCK XADDL: sync/atomic's CompareAndSwapInt32 and AddInt32 on amd64,
//     internal/runtime/atomic's Cas and Xadd), atomic and totally ordered with
//     every memory access (Intel SDM vol. 3A, "Memory Ordering in P6 and More
//     Recent Processor Families": loads are not reordered with locked
//     instructions, and "Locked Instructions Have a Total Order"), so an
//     aligned 4-byte MOVL load of m.state returns the value of the latest such
//     write in memory order, exactly what sync/atomic.LoadInt32 (a plain MOVL
//     on amd64) returns;
//   - gc does not move or reuse the load across the runtime_SemacquireMutex
//     call before it (a call to another package's function, which may write
//     any memory: gc never caches a heap load across such a call), nor across
//     sync/atomic operations, which gc compiles as memory-clobbering
//     intrinsics (cmd/compile's ssagen intrinsics.go: the atomic ops thread the
//     memory state).
// It is not claimed for other architectures (arm64, ppc64, ...), where a plain
// load may return an older value than an atomic load.
//
// The claim: on linux/amd64, every run of Go's mutex.go is a run of this
// reference implementation, so a property proved of every run of the
// reference implementation (internal.sync.Mutex.{Lock,TryLock,Unlock}.spec)
// holds of Go's Mutex.

package sync

import (
	"internal/gomodel"
	"internal/race"
	"sync/atomic"
	"unsafe"
)

// REFERENCE: racyState is the value of a racy plain read of m.state: an
// arbitrary int32 (gomodel.ChooseUint64, truncated), which includes every
// value the Go memory model lets the read return (see the file's comment). In
// Go (gomodel's body: 0) it is the current value, read atomically, so that the
// overlay's tests run the real algorithm.
func racyState(m *Mutex) int32 {
	if gomodel.Choose() {
		return int32(gomodel.ChooseUint64())
	}
	return atomic.LoadInt32(&m.state)
}

// MODEL: Go's TryLock, verbatim but for its racy read of m.state (REFERENCE:
// below), which is racyState: an arbitrary int32 includes every value the read
// can return (the file comment).
//
// TryLock tries to lock m and reports whether it succeeded.
//
// See package [sync.Mutex] documentation.
func (m *Mutex) TryLock() bool {
	old := racyState(m) // REFERENCE: was old := m.state
	if old&(mutexLocked|mutexStarving) != 0 {
		return false
	}

	// There may be a goroutine waiting for the mutex, but we are
	// running now and can try to grab the mutex before that
	// goroutine wakes up.
	if !atomic.CompareAndSwapInt32(&m.state, old, old|mutexLocked) {
		return false
	}

	if race.Enabled {
		race.Acquire(unsafe.Pointer(m))
	}
	return true
}

// MODEL: Go's lockSlow, verbatim but for its four racy reads of m.state
// (REFERENCE: below): three are racyState, an arbitrary int32, which includes
// every value they can return; the one after runtime_SemacquireMutex is an
// atomic load, which returns what that read returns on linux/amd64 (the file
// comment).
func (m *Mutex) lockSlow() {
	var waitStartTime int64
	starving := false
	awoke := false
	iter := 0
	old := racyState(m) // REFERENCE: was old := m.state
	for {
		// Don't spin in starvation mode, ownership is handed off to waiters
		// so we won't be able to acquire the mutex anyway.
		if old&(mutexLocked|mutexStarving) == mutexLocked && runtime_canSpin(iter) {
			// Active spinning makes sense.
			// Try to set mutexWoken flag to inform Unlock
			// to not wake other blocked goroutines.
			if !awoke && old&mutexWoken == 0 && old>>mutexWaiterShift != 0 &&
				atomic.CompareAndSwapInt32(&m.state, old, old|mutexWoken) {
				awoke = true
			}
			runtime_doSpin()
			iter++
			old = racyState(m) // REFERENCE: was old = m.state
			continue
		}
		new := old
		// Don't try to acquire starving mutex, new arriving goroutines must queue.
		if old&mutexStarving == 0 {
			new |= mutexLocked
		}
		if old&(mutexLocked|mutexStarving) != 0 {
			new += 1 << mutexWaiterShift
		}
		// The current goroutine switches mutex to starvation mode.
		// But if the mutex is currently unlocked, don't do the switch.
		// Unlock expects that starving mutex has waiters, which will not
		// be true in this case.
		if starving && old&mutexLocked != 0 {
			new |= mutexStarving
		}
		if awoke {
			// The goroutine has been woken from sleep,
			// so we need to reset the flag in either case.
			if new&mutexWoken == 0 {
				throw("sync: inconsistent mutex state")
			}
			new &^= mutexWoken
		}
		if atomic.CompareAndSwapInt32(&m.state, old, new) {
			if old&(mutexLocked|mutexStarving) == 0 {
				break // locked the mutex with CAS
			}
			// If we were already waiting before, queue at the front of the queue.
			queueLifo := waitStartTime != 0
			if waitStartTime == 0 {
				waitStartTime = runtime_nanotime()
			}
			runtime_SemacquireMutex(&m.sema, queueLifo, 2)
			starving = starving || runtime_nanotime()-waitStartTime > starvationThresholdNs
			old = atomic.LoadInt32(&m.state) // REFERENCE: was old = m.state (an atomic load: see the file's comment)
			if old&mutexStarving != 0 {
				// If this goroutine was woken and mutex is in starvation mode,
				// ownership was handed off to us but mutex is in somewhat
				// inconsistent state: mutexLocked is not set and we are still
				// accounted as waiter. Fix that.
				if old&(mutexLocked|mutexWoken) != 0 || old>>mutexWaiterShift == 0 {
					throw("sync: inconsistent mutex state")
				}
				delta := int32(mutexLocked - 1<<mutexWaiterShift)
				if !starving || old>>mutexWaiterShift == 1 {
					// Exit starvation mode.
					// Critical to do it here and consider wait time.
					// Starvation mode is so inefficient, that two goroutines
					// can go lock-step infinitely once they switch mutex
					// to starvation mode.
					delta -= mutexStarving
				}
				atomic.AddInt32(&m.state, delta)
				break
			}
			awoke = true
			iter = 0
		} else {
			old = racyState(m) // REFERENCE: was old = m.state
		}
	}

	if race.Enabled {
		race.Acquire(unsafe.Pointer(m))
	}
}

// MODEL: Go's unlockSlow, verbatim but for its racy read of m.state
// (REFERENCE: below), which is racyState: an arbitrary int32 includes every
// value the read can return (the file comment).
func (m *Mutex) unlockSlow(new int32) {
	if (new+mutexLocked)&mutexLocked == 0 {
		fatal("sync: unlock of unlocked mutex")
	}
	if new&mutexStarving == 0 {
		old := new
		for {
			// If there are no waiters or a goroutine has already
			// been woken or grabbed the lock, no need to wake anyone.
			// In starvation mode ownership is directly handed off from unlocking
			// goroutine to the next waiter. We are not part of this chain,
			// since we did not observe mutexStarving when we unlocked the mutex above.
			// So get off the way.
			if old>>mutexWaiterShift == 0 || old&(mutexLocked|mutexWoken|mutexStarving) != 0 {
				return
			}
			// Grab the right to wake someone.
			new = (old - 1<<mutexWaiterShift) | mutexWoken
			if atomic.CompareAndSwapInt32(&m.state, old, new) {
				runtime_Semrelease(&m.sema, false, 2)
				return
			}
			old = racyState(m) // REFERENCE: was old = m.state
		}
	} else {
		// Starving mode: handoff mutex ownership to the next waiter, and yield
		// our time slice so that the next waiter can start to run immediately.
		// Note: mutexLocked is not set, the waiter will set it after wakeup.
		// But mutex is still considered locked if mutexStarving is set,
		// so new coming goroutines won't acquire it.
		runtime_Semrelease(&m.sema, true, 2)
	}
}
