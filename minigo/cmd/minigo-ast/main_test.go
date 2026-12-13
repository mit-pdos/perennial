package main

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func body(lines ...string) string {
	return "package main\n\nfunc main() {\n" + strings.Join(lines, "\n") + "\n}\n"
}

func TestTranslate(t *testing.T) {
	for _, test := range []struct{ src, want string }{
		{"package main\nfunc main() {}", "[]"},
		{body("var x uint64", "x = x"), `[ .decl "x" none, .assign "x" (.var "x") ]`},
		{body("x := uint64(1)<<63 + 5/2", "_ = x"),
			`[ .decl "x" (some (.lit 9223372036854775810)), .discard (.var "x") ]`},
		{body("var x = uint64(0xff); _ = 1 - 2*(x/3) - (2 - 1)"),
			`[ .decl "x" (some (.lit 255)), .discard (.bin .sub (.bin .sub (.lit 1) ` +
				`(.bin .mul (.lit 2) (.bin .div (.var "x") (.lit 3)))) (.lit 1)) ]`},
		{body("_ = uint64(1.0)"), `[ .discard (.lit 1) ]`},
	} {
		got, err := translate("x.go", []byte(test.src))
		if err != nil {
			t.Errorf("%v\n%s", err, test.src)
		} else if got := strings.Join(strings.Fields(got), " "); got != test.want {
			t.Errorf("got  %s\nwant %s\n%s", got, test.want, test.src)
		}
	}
}

func TestRejects(t *testing.T) {
	for _, test := range []struct{ src, err string }{
		// Not Go.
		{"", "expected 'package'"},
		{body("var x uint64"), "declared and not used"},
		{body("var x uint64", "x = 1"), "declared and not used"},
		{body("var x uint64 = x"), "undefined: x"},
		{body("y = 1"), "undefined: y"},
		{body("var x uint64", "var x uint64", "_ = x"), "redeclared"},
		{body("var x uint64 = 1 - 2", "_ = x"), "overflows"},
		{body("var x uint64 = 18446744073709551616", "_ = x"), "overflows"},
		{body("var x uint64", "_ = x / 0"), "division by zero"},
		{"package main\nfunc main()", "only declaration"},
		// Go, but not supported.
		{"package p\nfunc main() {}", "package must be main"},
		{"package main", "no func main"},
		{"package main\nfunc main() {}\nfunc f() {}", "only declaration"},
		{"package main\nvar x uint64\nfunc main() {}", "only declaration"},
		{"package main\nimport _ \"unsafe\"\nfunc main() {}", "could not import"},
		{body("x := 1", "_ = x"), "x has type int"},
		{body("var x uint32", "_ = x"), "x has type uint32"},
		{body("type T uint64", "var x T", "_ = x"), "unsupported statement"},
		{body("_ = 1"), "expression has type int"},
		{body("var x uint64", "_ = x == x"), "expression has type bool"},
		{body("const c = 1"), "unsupported statement"},
		{body("var x, y uint64", "_ = x + y"), "one variable can be declared"},
		{body("x, y := uint64(1), uint64(2)", "_ = x + y"), "one variable can be assigned"},
		{body("var (\nx uint64\ny uint64\n)", "_ = x + y"), "unsupported statement"},
		{body("var _ uint64"), "must have a name"},
		{body("var x uint64", "x += 1", "_ = x"), "unsupported statement"},
		{body("var x uint64", "x++", "_ = x"), "unsupported statement"},
		{body("var x uint64", "_ = -x"), "unsupported expression"},
		{body("var x uint64", "_ = x & 1"), "unsupported expression"},
		{body("var x uint64", "_ = x << 1"), "unsupported expression"},
		{body("var x uint64", "_ = uint64(x)"), "unsupported expression"},
		{body("var x uint64", "_ = min(x, x)"), "unsupported expression"},
		{body("p := new(uint64)", "_ = p"), "p has type *uint64"},
		{body("var x [1]uint64", "x[0] = 1"), "x has type [1]uint64"},
		{body("println()"), "unsupported statement"},
		{body("{", "}"), "unsupported statement"},
		{body("if true {", "}"), "unsupported statement"},
		{body("return"), "unsupported statement"},
		{body("go func() {}()"), "unsupported statement"},
	} {
		prog, err := translate("x.go", []byte(test.src))
		if err == nil {
			t.Errorf("accepted as %s\n%s", prog, test.src)
		} else if !strings.Contains(err.Error(), test.err) || !strings.HasPrefix(err.Error(), "x.go:") {
			t.Errorf("error %q does not contain %q and a position\n%s", err, test.err, test.src)
		}
	}
}

// genSrc returns the lines of the body of a random program that computes a hash
// of its variables; translate accepts the program once it uses hash.
func genSrc(r *rand.Rand) []string {
	for {
		lines := genLines(r)
		// Constant subexpressions can overflow or divide by zero.
		if _, err := translate("x.go", []byte(body(append(lines, "_ = hash")...))); err == nil {
			return lines
		}
	}
}

// genLines is one attempt of genSrc. Operands are biased towards small values
// and towards the boundaries of uint64, and divisors towards literals, so that
// most programs do not panic.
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
		return fmt.Sprint(r.Uint64() >> r.Intn(64))
	}
	var expr func(depth int) string
	expr = func(depth int) string {
		if depth == 0 || r.Intn(5) == 0 {
			return vars[r.Intn(len(vars))]
		}
		op := []string{"+", "-", "*", "/", "%"}[r.Intn(5)]
		lhs, rhs := expr(depth-1), expr(depth-1)
		if r.Intn(4) == 0 {
			lhs = lit()
		}
		if r.Intn(4) == 0 || (op == "/" || op == "%") && r.Intn(10) != 0 {
			rhs = lit()
		}
		s := lhs + " " + op + " " + rhs
		if r.Intn(2) == 0 {
			s = "(" + s + ")"
		}
		return s
	}
	for range 2 + r.Intn(8) {
		x := fmt.Sprintf("x%d", len(vars))
		switch {
		case len(vars) == 0 || r.Intn(4) == 0:
			lines = append(lines, "var "+x+" uint64 = "+lit())
		case r.Intn(4) == 0:
			lines = append(lines, "var "+x+" uint64")
		default:
			lines = append(lines, x+" := "+vars[0]+" + "+expr(4))
		}
		vars = append(vars, x)
		lines = append(lines, vars[r.Intn(len(vars))]+" = "+expr(4))
		lines = append(lines, "_ = "+vars[0]+" - "+expr(2))
	}
	lines = append(lines, "var hash uint64")
	for _, x := range vars {
		lines = append(lines, "hash = hash * 31 + "+x)
	}
	return lines
}

// command returns the exit status, standard output and standard error of a
// command.
func command(t *testing.T, name string, args ...string) (int, string, string) {
	t.Helper()
	cmd := exec.Command(name, args...)
	var stdout, stderr strings.Builder
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	if _, ok := err.(*exec.ExitError); err != nil && !ok {
		t.Fatal(err)
	}
	return cmd.ProcessState.ExitCode(), stdout.String(), stderr.String()
}

// TestDifferential compiles programs with minigo and with the Go toolchain, runs
// them (minigo's under $QEMU_RISCV64, by default qemu-riscv64), and compares
// their exit statuses and the final values of their variables.
func TestDifferential(t *testing.T) {
	qemu := os.Getenv("QEMU_RISCV64")
	if qemu == "" {
		qemu = "qemu-riscv64"
	}
	for _, tool := range []string{qemu, "lake"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip(err)
		}
	}
	t.Chdir("../../..") // the root of the repository, for lake
	if status, out, stderr := command(t, "lake", "build", "MiniGo"); status != 0 {
		t.Fatalf("lake build:\n%s%s", out, stderr)
	}
	dir := t.TempDir()

	// The programs to compile with minigo, and the statuses they should exit with.
	type program struct {
		src    string
		status int
	}
	var programs []program

	runGo := func(src string) (int, string) {
		file, exe := filepath.Join(dir, "x.go"), filepath.Join(dir, "x")
		if err := os.WriteFile(file, []byte(src), 0o666); err != nil {
			t.Fatal(err)
		}
		if status, _, stderr := command(t, "go", "build", "-o", exe, file); status != 0 {
			t.Fatalf("go build:\n%s\n%s", stderr, src)
		}
		status, _, stderr := command(t, exe)
		if status != 0 && !(status == 2 && strings.Contains(stderr, "integer divide by zero")) {
			t.Fatalf("status %d\n%s\n%s", status, stderr, src)
		}
		return status, stderr
	}

	// Fixed programs.
	example, err := os.ReadFile("minigo/testdata/example.go")
	if err != nil {
		t.Fatal(err)
	}
	var slots []string // exactly as many as there are
	for i := range 254 {
		slots = append(slots, fmt.Sprintf("x%d := uint64(%d); _ = x%d", i, i, i))
	}
	slots = append(slots, "x0 = 1 / (x253 - 253)")
	for _, src := range []string{
		string(example),
		body(),
		body("var x uint64", "_ = 1 / x"),
		body("var x uint64", "_ = 1 % x"),
		body(slots...),
	} {
		status, _ := runGo(src)
		programs = append(programs, program{src, status})
	}
	fixed := len(programs)

	// Random programs.
	const n = 200
	panics := 0
	for seed := range n {
		lines := genSrc(rand.New(rand.NewSource(int64(seed))))
		with := func(line string) string {
			return body(append(lines[:len(lines):len(lines)], line)...)
		}
		status, out := runGo(with("println(hash)"))
		if status != 0 {
			panics++
			programs = append(programs, program{with("_ = hash"), status})
			continue
		}
		// minigo cannot print, but can divide by zero if hash has a given value.
		var hash uint64
		if _, err := fmt.Sscan(out, &hash); err != nil {
			t.Fatal(err)
		}
		programs = append(programs,
			program{with(fmt.Sprintf("_ = 1 / (hash - %d)", hash)), 2},
			program{with(fmt.Sprintf("_ = 1 / (hash - %d)", hash+1)), 0})
	}
	t.Logf("%d fixed programs; %d random programs, %d of which panic", fixed, n, panics)
	if panics == 0 || panics > n/2 {
		t.Errorf("bad mix of programs: %d of %d panic", panics, n)
	}

	// Compile them all with one run of Lean.
	var lean strings.Builder
	lean.WriteString("import MiniGo\n\nopen MiniGo\n\n")
	for i, p := range programs {
		prog, err := translate("x.go", []byte(p.src))
		if err != nil {
			t.Fatalf("%v\n%s", err, p.src)
		}
		fmt.Fprintf(&lean, "def p%d : Program := %s\n\n", i, prog)
	}
	lean.WriteString(`-- What compile rejects.
#guard (compile []).isSome
#guard compile [.assign "x" (.lit 1)] = none
#guard compile [.decl "x" (some (.var "x"))] = none
#guard compile [.decl "x" none, .decl "x" none] = none
def declare (n : Nat) : Program := (List.range n).map fun i => .decl (toString i) none
#guard (compile (declare 256)).isSome
#guard compile (declare 257) = none
#guard (compile (declare 255 ++ [.discard (.bin .add (.lit 1) (.lit 2))])).isSome
#guard compile (declare 256 ++ [.discard (.bin .add (.lit 1) (.lit 2))]) = none

`)
	lean.WriteString("def main (args : List String) : IO Unit := do\n  let dir : System.FilePath := args.head!\n")
	for i := range programs {
		fmt.Fprintf(&lean, "  writeExecutable p%d (dir / \"p%d\")\n", i, i)
	}
	file := filepath.Join(dir, "Programs.lean")
	if err := os.WriteFile(file, []byte(lean.String()), 0o666); err != nil {
		t.Fatal(err)
	}
	if status, out, stderr := command(t, "lake", "env", "lean", "--run", file, dir); status != 0 {
		t.Fatalf("lean:\n%.4000s%s", out, stderr)
	}
	for i, p := range programs {
		status, _, stderr := command(t, qemu, filepath.Join(dir, fmt.Sprintf("p%d", i)))
		if status != p.status {
			t.Errorf("status %d, should be %d %s\n%s", status, p.status, stderr, p.src)
		}
	}
	t.Logf("%d binaries run", len(programs))
}
