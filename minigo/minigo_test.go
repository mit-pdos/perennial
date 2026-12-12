package minigo

import (
	"fmt"
	"go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"go/types"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// goAccepts says whether Go accepts src.
func goAccepts(src []byte) error {
	fset := gotoken.NewFileSet()
	f, err := goparser.ParseFile(fset, "x.go", src, goparser.SkipObjectResolution)
	if err != nil {
		return err
	}
	_, err = new(types.Config).Check("main", fset, []*ast.File{f}, nil)
	return err
}

func body(lines ...string) string {
	return "package main\n\nfunc main() {\n" + strings.Join(lines, "\n") + "\n}\n"
}

func TestAccepts(t *testing.T) {
	for _, src := range []string{
		"package main\nfunc main() {}",
		body("var x uint64", "_ = x"),
		body("var x uint64 = 18446744073709551615 // max", "x = (x +", "1) * 2"),
		body("var main uint64", "//", "main = main"),
	} {
		if _, err := Compile([]byte(src)); err != nil {
			t.Errorf("line %d: %s\n%s", err.Line, err.Msg, src)
		}
		if err := goAccepts([]byte(src)); err != nil {
			t.Errorf("Go rejects: %v\n%s", err, src)
		}
	}
}

func TestRejects(t *testing.T) {
	var many []string
	for i := range 257 {
		many = append(many, fmt.Sprintf("var x%d uint64\n_ = x%d", i, i))
	}
	for _, src := range []string{
		"",
		"package main\n",
		"package p\nfunc main() {}\n",
		"package main\nfunc main() {}\nfunc main() {}\n",
		"package main\nfunc main() {",
		body("var x uint64"),
		body("var x uint64", "x = 1"),
		body("var x uint64 = x"),
		body("var x uint64", "var x uint64", "_ = x"),
		body("var uint64 uint64", "_ = uint64"),
		body("var go uint64"),
		body("x := 1", "_ = x"),
		body("y = 1"),
		body("var x uint64", "x = _"),
		body("_ = 1"),
		body("var x uint64 = 1 - 2", "_ = x"),
		body("var x uint64 = 010", "_ = x"),
		body("var x uint64 = 18446744073709551616", "_ = x"),
		body("var x uint64", "_ = x / 0"),
		body("var x uint64", "_ = x % (0)"),
		body("var x uint64", "_ = x", "+ x"),
		body("var x uint64", "_ = -x"),
		body("var x uint64; _ = x"),
		body("//go:embed foo", "var x uint64", "_ = x"),
		body("// \x00"),
		body(many...),
		body("var x uint64", "_ = "+strings.Repeat("x+(", 256)+"x"+strings.Repeat(")", 256)),
	} {
		if _, err := Compile([]byte(src)); err == nil {
			t.Errorf("accepted:\n%s", src)
		}
	}
}

// genSrc returns the lines of the body of a random program that computes a hash
// of its variables; the program is accepted once it uses hash.
func genSrc(r *rand.Rand) []string {
	for {
		lines := genLines(r)
		// Operators can end up between two literals, as in `x - 5` * `3 / y`.
		if _, err := Compile([]byte(body(append(lines, "_ = hash")...))); err == nil {
			return lines
		} else if err.Msg != "constant expressions are not supported" {
			panic(err.Msg + "\n" + body(lines...))
		}
	}
}

// genLines is one attempt of genSrc. Operands are biased towards small values
// and towards the boundaries of uint64.
func genLines(r *rand.Rand) []string {
	var lines, vars []string
	lit := func() string {
		switch r.Intn(4) {
		case 0:
			return fmt.Sprint(1 + r.Intn(10))
		case 1:
			return fmt.Sprint(uint64(1)<<r.Intn(64) + uint64(r.Intn(3)))
		case 2:
			return fmt.Sprint(^uint64(0) - uint64(r.Intn(3)))
		}
		return fmt.Sprint(r.Uint64()>>r.Intn(64) | 1)
	}
	var expr func(depth int) string
	expr = func(depth int) string {
		if depth == 0 || r.Intn(5) == 0 {
			return vars[r.Intn(len(vars))]
		}
		op := []string{"+", "-", "*", "/", "%"}[r.Intn(5)]
		l, rhs := expr(depth-1), expr(depth-1)
		switch r.Intn(4) {
		case 0:
			l = lit()
		case 1:
			rhs = lit()
		}
		if (op == "/" || op == "%") && r.Intn(8) != 0 {
			// Variables are often zero; most programs should not panic.
			l, rhs = expr(depth-1), lit()
		}
		s := l + " " + op + " " + rhs
		if r.Intn(2) == 0 {
			s = "(" + s + ")"
		}
		return s
	}
	for range 2 + r.Intn(8) {
		x := fmt.Sprintf("x%d", len(vars))
		if len(vars) == 0 || r.Intn(3) == 0 {
			lines = append(lines, "var "+x+" uint64 = "+lit())
		} else {
			lines = append(lines, "var "+x+" uint64 = "+expr(4))
		}
		vars = append(vars, x)
		lines = append(lines, vars[r.Intn(len(vars))]+" = "+expr(4))
		lines = append(lines, "_ = "+expr(2))
	}
	lines = append(lines, "var hash uint64")
	for _, x := range vars {
		lines = append(lines, "hash = hash * 31 + "+x)
	}
	return lines
}

// TestSubset checks on mutated programs that Go accepts what minigo accepts.
func TestSubset(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	extra := []string{"0", "1", "00", "_", "x0", "x1", "+", "-", "/", "*", "%", "=", "(", ")", "{", "}",
		"\n", " ", "//", "//x", "// ", "/*", "*/", ";", ":=", "var", "uint64", "main", "return", "1e3", "é", "\x00", "\r"}
	accepted := 0
	for range 200000 {
		lines := genSrc(r)
		toks := strings.SplitAfter(body(append(lines, "_ = hash")...), " ")
		for range 1 + r.Intn(3) {
			i, j := r.Intn(len(toks)), r.Intn(len(toks))
			switch r.Intn(4) {
			case 0:
				toks[i] = ""
			case 1:
				toks[i] = extra[r.Intn(len(extra))] + " "
			case 2:
				toks[i] += extra[r.Intn(len(extra))]
			case 3:
				toks[i], toks[j] = toks[j], toks[i]
			}
		}
		src := []byte(strings.Join(toks, ""))
		if _, cerr := Compile(src); cerr != nil {
			continue
		}
		accepted++
		if err := goAccepts(src); err != nil {
			t.Fatalf("Go rejects: %v\n%s", err, src)
		}
	}
	t.Logf("%d mutants accepted", accepted)
	if accepted < 1000 {
		t.Errorf("only %d mutants accepted", accepted)
	}
}

// run returns the exit status and standard error of a command.
func run(t *testing.T, name string, args ...string) (int, string) {
	t.Helper()
	cmd := exec.Command(name, args...)
	var stderr strings.Builder
	cmd.Stderr = &stderr
	err := cmd.Run()
	if _, ok := err.(*exec.ExitError); err != nil && !ok {
		t.Fatal(err)
	}
	return cmd.ProcessState.ExitCode(), stderr.String()
}

// TestDifferential runs programs compiled by minigo (under $QEMU_RISCV64, by
// default qemu-riscv64) and by the Go toolchain, and compares exit statuses and
// the final values of the variables.
func TestDifferential(t *testing.T) {
	qemu := os.Getenv("QEMU_RISCV64")
	if qemu == "" {
		qemu = "qemu-riscv64"
	}
	if _, err := exec.LookPath(qemu); err != nil {
		t.Skip("no qemu-riscv64; set QEMU_RISCV64")
	}
	dir := t.TempDir()

	runGo := func(t *testing.T, name, src string) (int, string) {
		file, exe := filepath.Join(dir, name+".go"), filepath.Join(dir, name)
		if err := os.WriteFile(file, []byte(src), 0o666); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command("go", "build", "-o", exe, file).CombinedOutput(); err != nil {
			t.Fatalf("go build: %v\n%s\n%s", err, out, src)
		}
		defer os.Remove(exe)
		return run(t, exe)
	}
	runMini := func(t *testing.T, name, src string) int {
		bin, cerr := Compile([]byte(src))
		if cerr != nil {
			t.Fatalf("line %d: %s\n%s", cerr.Line, cerr.Msg, src)
		}
		exe := filepath.Join(dir, name+".riscv")
		if err := os.WriteFile(exe, bin, 0o777); err != nil {
			t.Fatal(err)
		}
		status, _ := run(t, qemu, exe)
		return status
	}

	t.Run("example", func(t *testing.T) {
		src, err := os.ReadFile("testdata/example.go")
		if err != nil {
			t.Fatal(err)
		}
		want, _ := runGo(t, "example", string(src))
		if got := runMini(t, "example", string(src)); got != want || got != 2 {
			t.Errorf("status %d, Go's is %d", got, want)
		}
	})

	var n, panics int
	for seed := range 200 {
		name := fmt.Sprintf("rand%d", seed)
		t.Run(name, func(t *testing.T) {
			lines := genSrc(rand.New(rand.NewSource(int64(seed))))
			with := func(line string) string {
				return body(append(lines[:len(lines):len(lines)], line)...)
			}
			n++
			status, out := runGo(t, name, with("println(hash)"))
			if status != 0 {
				panics++
				if got := runMini(t, name, with("_ = hash")); got != status {
					t.Errorf("status %d, Go's is %d\n%s", got, status, with("_ = hash"))
				}
				return
			}
			// minigo cannot print, but can divide by zero if hash has a given value.
			var hash uint64
			if _, err := fmt.Sscan(out, &hash); err != nil {
				t.Fatal(err)
			}
			src := with(fmt.Sprintf("_ = 1 / (hash - %d)", hash))
			if got := runMini(t, name, src); got != 2 {
				t.Errorf("hash is not %d\n%s", hash, src)
			}
			if got := runMini(t, name, with(fmt.Sprintf("_ = 1 / (hash - %d)", hash+1))); got != 0 {
				t.Errorf("status %d, Go's is 0\n%s", got, src)
			}
		})
	}
	t.Logf("%d random programs, %d of which panic", n, panics)
	if panics == 0 || panics > n/2 {
		t.Errorf("bad mix of programs: %d of %d panic", panics, n)
	}
}
