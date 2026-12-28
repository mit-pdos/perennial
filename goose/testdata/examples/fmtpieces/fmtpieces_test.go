package fmtpieces

import (
	"runtime/debug"
	"strings"
	"testing"
)

// TestKept runs Kept against the real fmt: only the two outcomes of its documentation occur, and
// with the garbage collector off the second one does (the pool may still, rarely, hand out another
// printer).
func TestKept(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	s := strings.Repeat("s", 1<<17) // free drops a printer with a buffer this large
	seen := map[string]int{}
	for i := 0; i < 200; i++ {
		seen[Kept(s)]++
	}
	t.Log(seen)
	if seen["abXXXXXX"] == 0 || seen["abXXXXXX"]+seen["XXXXXXXX"] != 200 {
		t.Fatalf("Kept: %v", seen)
	}
}
