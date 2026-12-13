package runtime

// Evidence for the process environment's value (the environment is the per-machine state of an
// OS extension named "os", not of core GooseLang: etcd-grove's fsExt, whose OsState.env docstring
// states the value below; Perennial/TrustedCode/syscall.lean: envGet, the primitive stub, the
// extension's operation Getenv) and for the Go model of syscall.Getenv over it (goose/model/overlay/syscall/env.go), under which
// os.Getenv is translated. A child process is launched with a crafted envp (syscall.ForkExec,
// which passes it as given: os/exec would deduplicate it) and compares, for each key, what Go's
// os.Getenv and syscall.Getenv return with
//
//   - stateEnv(envp, key), the value the environment's docstring gives for a real process: for a
//     non-empty key without '=', the text after the first '=' of the first entry that contains
//     '=' and whose text before its first '=' is key, else "";
//   - the model of syscall.Getenv over it: (stateEnv(envp, key), found) where found is true when
//     the value is non-empty, and either when it is "".
//
// The cases: unset keys, empty values ("K="), duplicate keys (the first wins), values containing
// '=', entries without '=', empty entries, the empty key, keys containing '=', repeated reads in
// one run; then random environments. envp is read back from /proc/self/environ (the kernel's
// copy of what execve was given), so the check does not rely on Go's own reading of it.
//
// Run as is, the test checks the real Getenv against the model's statement. Under the overlay of
// etc/model-tests.sh, syscall.Getenv is the model itself (with envGet's gc body), so the same
// comparison checks the model's Go.

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"flag"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"syscall"
	"testing"
)

const envChildMarker = "goose-env-child"

// stateEnv is the environment's value for envp, as the extension's docstring defines it.
func stateEnv(envp []string, key string) string {
	if key == "" || strings.Contains(key, "=") {
		return ""
	}
	for _, s := range envp {
		if i := strings.IndexByte(s, '='); i >= 0 && s[:i] == key {
			return s[i+1:]
		}
	}
	return ""
}

func procEnviron() ([]string, error) {
	b, err := os.ReadFile("/proc/self/environ")
	if err != nil {
		return nil, err
	}
	var envp []string
	for _, e := range bytes.Split(b, []byte{0}) {
		envp = append(envp, string(e))
	}
	// the file ends with a NUL: drop the empty field after it
	if len(envp) > 0 && envp[len(envp)-1] == "" {
		envp = envp[:len(envp)-1]
	}
	return envp, nil
}

// say writes a line to the parent. Not with fmt: under etc/model-tests.sh's overlay, fmt's
// models print an empty string in gc.
func say(line string) {
	os.Stdout.WriteString(line + "\n")
}

// TestEnvChild is the child: it does nothing unless launched by runEnvChild.
func TestEnvChild(t *testing.T) {
	args := flag.Args()
	if len(args) == 0 || args[0] != envChildMarker {
		t.Skip("run by TestEnv")
	}
	envp, err := procEnviron()
	if err != nil {
		say("error " + err.Error())
		return
	}
	for _, a := range args[1:] {
		kb, err := hex.DecodeString(a)
		if err != nil {
			say("error " + err.Error())
			return
		}
		key := string(kb)
		want := stateEnv(envp, key)
		for range 2 {
			v := os.Getenv(key)
			sv, found := syscall.Getenv(key)
			q := strconv.Quote
			switch {
			case v != want:
				say("mismatch os.Getenv(" + q(key) + ") = " + q(v) + ", want " + q(want))
			case sv != want:
				say("mismatch syscall.Getenv(" + q(key) + ") = " + q(sv) + ", want " + q(want))
			case want != "" && !found:
				say("mismatch syscall.Getenv(" + q(key) + "): found false for " + q(want))
			default:
				say("ok " + hex.EncodeToString(kb))
			}
		}
	}
}

// runEnvChild runs TestEnvChild with the environment envp, querying keys; it returns the
// child's lines.
func runEnvChild(t *testing.T, envp []string, keys []string) []string {
	t.Helper()
	bin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	argv := []string{bin, "-test.run=^TestEnvChild$", "--", envChildMarker}
	for _, k := range keys {
		argv = append(argv, hex.EncodeToString([]byte(k)))
	}
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	pid, err := syscall.ForkExec(bin, argv, &syscall.ProcAttr{
		Env:   envp,
		Files: []uintptr{0, w.Fd(), 2},
	})
	w.Close()
	if err != nil {
		r.Close()
		t.Fatal(err)
	}
	var lines []string
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		lines = append(lines, sc.Text())
	}
	r.Close()
	var ws syscall.WaitStatus
	if _, err := syscall.Wait4(pid, &ws, 0, nil); err != nil {
		t.Fatal(err)
	}
	if !ws.Exited() || ws.ExitStatus() != 0 {
		t.Fatalf("child: %v, output %q", ws, lines)
	}
	return lines
}

func checkEnv(t *testing.T, envp []string, keys []string) {
	t.Helper()
	lines := runEnvChild(t, envp, keys)
	n := 0
	for _, l := range lines {
		switch {
		case strings.HasPrefix(l, "ok "):
			n++
		case strings.HasPrefix(l, "mismatch ") || strings.HasPrefix(l, "error "):
			t.Errorf("envp %q: %s", envp, l)
		}
	}
	if n != 2*len(keys) {
		t.Errorf("envp %q: %d of %d reads checked; output %q", envp, n, 2*len(keys), lines)
	}
}

func TestEnv(t *testing.T) {
	envp := []string{
		"ZZA=first", "ZZA=second", // duplicate: the first wins
		"ZZE=",            // set to empty
		"ZZEQ=a=b=c",      // a value containing '='
		"ZZNOEQ",          // an entry without '='
		"ZZK2", "ZZK2=v2", // an entry without '=', then the key's entry
		"",              // an empty entry
		"=ZZEMPTYKEY",   // an entry whose key is empty
		"ZZK=X=v",       // the key "ZZK", whose value starts with "X="
		"ZZB=b", "ZZB=", // duplicate, the second empty
		"ZZC=", "ZZC=c", // duplicate, the first empty
	}
	keys := []string{
		"ZZA", "ZZE", "ZZEQ", "ZZNOEQ", "ZZUNSET", "", "ZZK", "ZZK=X", "ZZEQ=a", "ZZB", "ZZC",
		"=ZZEMPTYKEY", "zza", "ZZK2",
	}
	checkEnv(t, envp, keys)
}

func TestEnvRandom(t *testing.T) {
	rnd := rand.New(rand.NewSource(1))
	parts := []string{"ZZ", "A", "B", "=", ""}
	word := func(n int) string {
		var b strings.Builder
		for range rnd.Intn(n + 1) {
			b.WriteString(parts[rnd.Intn(len(parts))])
		}
		return b.String()
	}
	for range 100 {
		var envp []string
		for range rnd.Intn(8) {
			e := "ZZ" + word(3)
			if rnd.Intn(4) != 0 {
				e += "=" + word(3)
			}
			envp = append(envp, e)
		}
		keys := []string{""}
		for range 6 {
			keys = append(keys, "ZZ"+word(3))
		}
		for _, e := range envp {
			if i := strings.IndexByte(e, '='); i >= 0 {
				keys = append(keys, e[:i])
			}
		}
		checkEnv(t, envp, keys)
	}
}
