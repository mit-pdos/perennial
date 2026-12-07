package runtime

// Evidence for the clock extension's semantics (Perennial/GooseLang/Ext/Clock/Impl.lean,
// clock_semantics and ClockStep), the model of the runtime's time.now (TrustedCode/time.lean,
// now.impl: ExternalOp "time" "now"). Each decision of the semantics, with its Lean names, what it
// allows or excludes, and the evidence. The tests read time.now itself (the runtime's time_now,
// pushed to time.now by linkname: runtime/timeasm.go on linux/amd64, vDSO clock_gettime of
// CLOCK_REALTIME then CLOCK_MONOTONIC in runtime/time_linux_amd64.s).
//
//  1. Monotonic within a boot (ClockStep: sint.Z m ≤ sint.Z mono for the boot's last reading
//     ClockLocal.last = some (m, _); the step is one atomic step). Excluded: a reading below one
//     that completed before it started, on any goroutine of the machine. Evidence: measured
//     (TestClockMonotonic: goroutines on every CPU, each checking its reading against the largest
//     reading published before it began), and documented: clock_gettime(2), CLOCK_MONOTONIC "a
//     nonsettable system-wide clock", which never goes back; Go's nanotime is the same clock.
//     The reading is ordered with the goroutine's memory operations as one step: on x86-64 the
//     vDSO fences the counter read after the earlier instructions (rdtsc_ordered), not before the
//     later ones, so a later load may in principle be performed first; for another goroutine to
//     observe that, the window (the counter read's latency) would have to cover a cache line's
//     transfer between cores. Measured (TestClockOrderedWithMemory: no store-then-read against
//     read-then-load outcome the step order excludes).
//  2. Wall-clock nanoseconds in [0, 1e9) (ClockStep: 0 ≤ sint.Z nsec < 1000000000). Excluded:
//     nanoseconds out of range. Evidence: measured (TestClockWallNsec), and documented: POSIX
//     clock_gettime returns a normalized timespec (tv_nsec in [0, 999999999]), whose tv_nsec the
//     runtime returns as nsec.
//  3. Wall-clock seconds arbitrary (ClockStep: any sec). Nothing excluded. Evidence: documented:
//     CLOCK_REALTIME is settable (clock_settime(2), settimeofday(2)) to any value, and steps.
//  4. A crash restarts the monotonic clock (clock_semantics.crash: last = none; initLocal: last =
//     none): a boot's first reading is any value. Nothing excluded. Evidence: documented
//     (CLOCK_MONOTONIC counts from an unspecified point, on Linux the boot) and measured
//     (TestClockRestart: a restarted process, which the model also treats as a crash, continues
//     the clock rather than restarting it, a behaviour the model allows).
//  5. Real time (ClockGlobal.now, the reading's real time in ClockLocal.last): model-only state
//     that every reading may advance by any amount, never stuck (clock_step_exists). Nothing a
//     program observes is excluded. Evidence: none needed (assumed: no real state).

import (
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	_ "unsafe" // for go:linkname
)

//go:linkname clockNow time.now
func clockNow() (sec int64, nsec int32, mono int64)

// TestClockMonotonic (decision 1): every goroutine reads the published maximum, then the clock,
// then checks its reading against that maximum (a reading that completed before this one started)
// and publishes its reading.
func TestClockMonotonic(t *testing.T) {
	var max atomic.Int64
	_, _, m0 := clockNow()
	max.Store(m0)
	var wg sync.WaitGroup
	var bad atomic.Int64
	for g := 0; g < 2*runtime.NumCPU(); g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 200000; i++ {
				before := max.Load()
				_, _, mono := clockNow()
				if mono < before {
					bad.Add(1)
				}
				for {
					cur := max.Load()
					if mono <= cur || max.CompareAndSwap(cur, mono) {
						break
					}
				}
			}
		}()
	}
	wg.Wait()
	if n := bad.Load(); n != 0 {
		t.Fatalf("%d monotonic readings below a reading that completed before them", n)
	}
}

// TestClockWallNsec (decision 2).
func TestClockWallNsec(t *testing.T) {
	for i := 0; i < 1000000; i++ {
		if _, nsec, _ := clockNow(); nsec < 0 || nsec >= 1e9 {
			t.Fatalf("wall clock nanoseconds %d out of [0, 1e9)", nsec)
		}
	}
}

const clockChildEnv = "GOOSE_CLOCK_CHILD"

// TestClockRestart (decision 4): a new process's first reading continues the clock (it is at
// least this process's last), which the model's crash allows (any first reading).
func TestClockRestart(t *testing.T) {
	if os.Getenv(clockChildEnv) == "1" {
		_, _, mono := clockNow()
		fmt.Printf("mono=%d\n", mono)
		return
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	_, _, last := clockNow()
	cmd := exec.Command(exe, "-test.run=^TestClockRestart$")
	cmd.Env = append(os.Environ(), clockChildEnv+"=1")
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("child: %v\n%s", err, out)
	}
	i := strings.Index(string(out), "mono=")
	if i < 0 {
		t.Fatalf("child printed no reading: %s", out)
	}
	f := strings.Fields(string(out)[i+len("mono="):])
	first, err := strconv.ParseInt(f[0], 10, 64)
	if err != nil {
		t.Fatal(err)
	}
	if first < last {
		t.Fatalf("restarted process read %d, below the previous process's %d", first, last)
	}
}

// TestClockOrderedWithMemory (decision 1, the reading as one step): goroutine A stores x = 1 then
// reads the clock (a); goroutine B reads the clock (b) then loads x (r). In every order of the
// steps, r == 0 puts B's reading before A's, so b <= a: the outcome r == 0 && b > a is excluded.
func TestClockOrderedWithMemory(t *testing.T) {
	if runtime.GOMAXPROCS(0) < 3 {
		t.Skip("needs 3 CPUs (two spinning goroutines and the driver)")
	}
	const n = 200000
	var x atomic.Int32
	var goA, goB, doneA, doneB atomic.Int64
	var a, b, r [n + 1]int64
	go func() {
		for i := int64(1); i <= n; i++ {
			for goA.Load() != i {
			}
			x.Store(1)
			_, _, a[i] = clockNow()
			doneA.Store(i)
		}
	}()
	go func() {
		for i := int64(1); i <= n; i++ {
			for goB.Load() != i {
			}
			_, _, b[i] = clockNow()
			r[i] = int64(x.Load())
			doneB.Store(i)
		}
	}()
	bad := 0
	for i := int64(1); i <= n; i++ {
		x.Store(0)
		goA.Store(i)
		goB.Store(i)
		for doneA.Load() != i || doneB.Load() != i {
		}
		if r[i] == 0 && b[i] > a[i] {
			bad++
		}
	}
	if bad != 0 {
		t.Fatalf("%d outcomes with r == 0 and b > a", bad)
	}
}
