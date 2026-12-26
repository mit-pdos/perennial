package runtime

// Evidence for the models of GOMAXPROCS and NumCPU (goose/model/overlay/runtime/debug.go):
// GOMAXPROCS returns a count that the program and its environment change, so the
// model's arbitrary integer, and ends the process exactly when its argument is
// positive and either negative or above math.MaxInt32-31 as an int32, where the
// model is stuck. (Counts too large for the machine's memory or for the thread
// limit are not tried: docs/KNOWN_LIMITATIONS.md, "Threads".)

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

const procsProg = `package main

import (
	"fmt"
	"os"
	"runtime"
	"strconv"
)

func main() {
	n, err := strconv.Atoi(os.Args[1])
	if err != nil {
		panic(err)
	}
	fmt.Println(runtime.GOMAXPROCS(n), runtime.GOMAXPROCS(0), runtime.NumCPU() > 0)
}
`

func TestGOMAXPROCS(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(procsProg), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module e\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "e")
	build := exec.Command(filepath.Join(runtime.GOROOT(), "bin", "go"), "build", "-o", bin, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "GOFLAGS=", "GOTOOLCHAIN=local")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	for _, c := range []struct{ arg, want string }{
		{"0", "3 3 true\n"},
		{"-9223372036854775808", "3 3 true\n"},
		{"1", "3 1 true\n"},
		{"5", "3 5 true\n"},
		{"4294967296", "3 3 true\n"}, // int32(n) is 0
		{"4294967297", "3 1 true\n"}, // int32(n) is 1
		{"2147483648", "fatal error: procresize: invalid arg"},
		{"9223372036854775807", "fatal error: procresize: invalid arg"},
		// pMask.resize's (nprocs+31)/32 overflows in int32 above math.MaxInt32-31
		{"2147483617", "fatal error: slice bounds out of range"},
		{"2147483647", "fatal error: slice bounds out of range"},
		{"6442450943", "fatal error: slice bounds out of range"}, // int32(n) is math.MaxInt32
	} {
		cmd := exec.Command(bin, c.arg)
		cmd.Env = append(os.Environ(), "GOMAXPROCS=3")
		out, err := cmd.CombinedOutput()
		fatal := strings.HasPrefix(c.want, "fatal")
		if !strings.HasPrefix(string(out), c.want) || (err != nil) != fatal {
			t.Errorf("GOMAXPROCS(%s): %v, output %.200q; want %q", c.arg, err, out, c.want)
		}
	}
}
