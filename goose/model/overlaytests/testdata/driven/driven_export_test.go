// The hooks of TestMutexContentionDriven (driven_ext_test.go), in package
// internal/sync: etc/model-tests.sh makes the Go bodies of the models of
// runtime_canSpin and runtime_nanotime (runtime.go) call drivenCanSpin and
// drivenNanotime, which return values the models allow (any bool, any int64)
// chosen at random, instead of gomodel's fixed false and 0; and it counts the
// handoffs runtime_Semrelease is asked for (drivenHandoffs), to show that
// starvation mode was reached.
package sync

import "sync/atomic"

var drivenSeed atomic.Uint64

// next is a xorshift64* step on a shared seed (internal/sync cannot import
// math/rand).
func next() uint64 {
	for {
		s := drivenSeed.Load()
		x := s
		if x == 0 {
			x = 0x9e3779b97f4a7c15
		}
		x ^= x >> 12
		x ^= x << 25
		x ^= x >> 27
		if drivenSeed.CompareAndSwap(s, x) {
			return x * 0x2545f4914f6cdd1d
		}
	}
}

var drivenSpins, drivenHandoffs atomic.Int64

func drivenCanSpin(i int) bool {
	if next()%2 == 0 {
		drivenSpins.Add(1)
		return true
	}
	return false
}

// drivenNanotime: a clock that often jumps by more than starvationThresholdNs.
func drivenNanotime() int64 {
	return int64(next() % 4_000_000)
}

// Driven reports how many times runtime_canSpin returned true and how many
// handoffs runtime_Semrelease was asked for.
func Driven() (spins, handoffs int64) {
	return drivenSpins.Load(), drivenHandoffs.Load()
}
