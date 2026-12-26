// The Go models of runtime.GOMAXPROCS and runtime.NumCPU
// (Perennial/Code/runtime.toml, [model]), spliced into debug.go in place of the
// real declarations.

package runtime

import "internal/gomodel"

// MODEL: GOMAXPROCS(n) returns the scheduler's processor count and, for n > 0,
// sets it to int32(n) with the world stopped (stopTheWorldGC). Go ends the
// process if int32(n) is then negative ("procresize: invalid arg") or above
// math.MaxInt32-31 (pMask.resize's (nprocs+31)/32 overflows in int32: "slice
// bounds out of range"); the model is stuck there. The result is any int, a new
// one at each call: the program, the environment and the runtime change the
// count, and the model relates it to none of them, not to the last n set and
// not to being positive. In gc builds it is 1: testing refuses to run with a
// count below 1.
// Evidence: goose/model/runtime/procs_test.go.
func GOMAXPROCS(n int) int {
	if n > 0 && (int32(n) < 0 || int32(n) > 2147483616) { // math.MaxInt32-31
		gomodel.Stuck()
	}
	return processors()
}

// MODEL: NumCPU() returns the number of CPUs the process could use when it
// started. The result is any int, as GOMAXPROCS's.
func NumCPU() int {
	return processors()
}

// processors is any int; in gc builds it is 1.
func processors() int {
	if gomodel.Choose() {
		return int(gomodel.ChooseUint64())
	}
	return 1
}
