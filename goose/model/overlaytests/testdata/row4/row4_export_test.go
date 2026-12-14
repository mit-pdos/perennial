// The hooks of TestRow4ArbitraryBreaksExclusion (row4_ext_test.go), in package
// internal/sync: etc/model-tests.sh replaces lockSlow's read of state after
// runtime_SemacquireMutex by row4Read.
package sync

import "sync/atomic"

// Row4Read gives the value of lockSlow's read after runtime_SemacquireMutex.
var Row4Read = func(m *Mutex) int32 { return atomic.LoadInt32(&m.state) }

func row4Read(m *Mutex) int32 { return Row4Read(m) }

// State is m.state, read atomically.
func State(m *Mutex) int32 { return atomic.LoadInt32(&m.state) }

const (
	MutexLocked      = mutexLocked
	MutexWoken       = mutexWoken
	MutexStarving    = mutexStarving
	MutexWaiterShift = mutexWaiterShift
)
