package cryptorand

// Evidence for the model of crypto/rand's default reader
// (goose/model/overlay/crypto/internal/sysrand: sysrand.Read fills its buffer
// or ends the process with status 2; Perennial/Code/crypto/internal/fips140.toml:
// fips140's init translated, check's not), measured on the build Perennial
// translates (linux/amd64, -tags purego):
//
//   - TestReadFillsAll: rand.Read and rand.Reader.Read return len(p), nil (Go's
//     documentation, crypto/rand/rand.go: "It never returns an error, and
//     always fills b entirely"), the specs' postcondition.
//   - TestFatalEndsProgram: the runtime's fatal, which crypto/rand.fatal and
//     crypto/internal/sysrand.fatal both are (runtime/panic.go: rand_fatal,
//     sysrand_fatal), ends the process with status 2, runs no deferred
//     function, and recover does not stop it: the behaviour of
//     internal/gomodel.Exit(2) (in gc, syscall.Exit by its symbol; its model,
//     syscall.Exit's, is AngelicExit: the calling goroutine never returns),
//     which the sysrand.Read model calls on a failed read. (A failing kernel
//     read cannot be provoked; a replaced Reader that fails reaches the same
//     runtime function through crypto/rand.Read.)
//   - TestFips140PuregoStart: a program importing crypto/rand starts for an
//     unset fips140 GODEBUG setting and for off, and panics before main for on,
//     only and debug (crypto/internal/fips140/check's init: purego) and for an
//     unknown value (crypto/internal/fips140's init): the condition
//     godebugFips140 = "" ∨ godebugFips140 = "off" of the specs. The model,
//     which does not run check's init, is stuck in drbg's init (fips140.CAST's
//     model) for on, only and debug: a failure there too.

import (
	"crypto/rand"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestReadFillsAll(t *testing.T) {
	for _, size := range []int{0, 1, 16, 4096, 1 << 20} {
		b := make([]byte, size)
		n, err := rand.Read(b)
		if n != size || err != nil {
			t.Fatalf("rand.Read of %d bytes: %d, %v", size, n, err)
		}
		n, err = rand.Reader.Read(b)
		if n != size || err != nil {
			t.Fatalf("rand.Reader.Read of %d bytes: %d, %v", size, n, err)
		}
		n, err = io.ReadFull(rand.Reader, b)
		if n != size || err != nil {
			t.Fatalf("io.ReadFull(rand.Reader) of %d bytes: %d, %v", size, n, err)
		}
	}
}

// build writes prog as a main package and builds it with -tags purego.
func build(t *testing.T, prog string) string {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(prog), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module e\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "e")
	cmd := exec.Command(filepath.Join(runtime.GOROOT(), "bin", "go"), "build", "-tags", "purego", "-o", bin, ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOFLAGS=", "GOTOOLCHAIN=local")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	return bin
}

const fatalProg = `package main

import (
	"crypto/rand"
	"errors"
	"fmt"
)

type failing struct{}

func (failing) Read([]byte) (int, error) { return 0, errors.New("boom") }

func main() {
	defer fmt.Println("deferred")
	defer func() {
		if r := recover(); r != nil {
			fmt.Println("recovered")
		}
	}()
	rand.Reader = failing{}
	rand.Read(make([]byte, 16))
	fmt.Println("returned")
}
`

func TestFatalEndsProgram(t *testing.T) {
	bin := build(t, fatalProg)
	cmd := exec.Command(bin)
	var stderr strings.Builder
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	ee, ok := err.(*exec.ExitError)
	if !ok || ee.ExitCode() != 2 {
		t.Fatalf("exit status: %v", err)
	}
	if len(out) != 0 {
		t.Fatalf("stdout %q: a deferred function ran, recover stopped it, or Read returned", out)
	}
	if !strings.Contains(stderr.String(), "fatal error: crypto/rand: failed to read random data") {
		t.Fatalf("stderr %q", stderr.String())
	}
}

const startProg = `package main

import (
	"crypto/rand"
	"fmt"
)

func main() {
	b := make([]byte, 16)
	n, err := rand.Read(b)
	fmt.Println(n, err)
}
`

func TestFips140PuregoStart(t *testing.T) {
	bin := build(t, startProg)
	for _, c := range []struct {
		setting string // "" for no fips140 entry in GODEBUG
		panics  string // "" if the program runs
	}{
		{"", ""},
		{"fips140=off", ""},
		{"fips140=on", "FIPS 140-3 mode is incompatible with the purego build tag"},
		{"fips140=only", "FIPS 140-3 mode is incompatible with the purego build tag"},
		{"fips140=debug", "FIPS 140-3 mode is incompatible with the purego build tag"},
		{"fips140=bogus", "fips140: unknown GODEBUG setting fips140=bogus"},
	} {
		cmd := exec.Command(bin)
		cmd.Env = []string{"GODEBUG=" + c.setting}
		var stderr strings.Builder
		cmd.Stderr = &stderr
		out, err := cmd.Output()
		if c.panics == "" {
			if err != nil || string(out) != "16 <nil>\n" {
				t.Fatalf("GODEBUG=%q: %v, stdout %q, stderr %q", c.setting, err, out, stderr.String())
			}
			continue
		}
		ee, ok := err.(*exec.ExitError)
		if !ok || ee.ExitCode() != 2 || len(out) != 0 ||
			!strings.Contains(stderr.String(), "panic: ") || !strings.Contains(stderr.String(), c.panics) {
			t.Fatalf("GODEBUG=%q: %v, stdout %q, stderr %q", c.setting, err, out, stderr.String())
		}
	}
}
