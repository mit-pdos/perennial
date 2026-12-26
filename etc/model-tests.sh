#!/usr/bin/env bash
# Runs the standard library's own tests of each package that has a Go model
# overlay (goose/model/overlay/<pkg>, the [model] table of
# Perennial/Code/<pkg>.toml) against the package with its models spliced in:
# evidence that each model has the real package's behaviour where the tests
# reach it. Needs the pinned go (etc/update-goose-new.py's GO_VERSION) first on
# PATH, with GOTOOLCHAIN=local: go1.26.0 does not find the overlay-added
# internal/gomodel.
#
# The tests left out are the ones a model fails by design (each MODEL: comment
# says why):
#   strings  TestSplit, ExampleSplit  an empty separator: Split's model is stuck
#                                     there (gomodel.Stuck, which blocks in gc)
#            TestBuilderGrow, TestBuilderAllocs, TestBuilderGrowSizeclasses,
#            TestReplace              allocation counts: Builder.String's model
#                                     copies the buffer, and copyCheck's stores
#                                     b in b.addr, so b escapes; and
#                                     internal/bytealg.MakeNoZero's Go body
#                                     allocates exactly the length asked for,
#                                     not gc's size class
#            TestBuilderCopyPanic     copyCheck's model is stuck (gomodel.Stuck,
#                                     which blocks in gc) where Go's check
#                                     fails, and Reset's model keeps b.addr
#   errors   TestIs                   its uncomparable target (#13): Is's model
#                                     compares it, which panics in gc (and is
#                                     stuck in GooseLang)
#   time     TestAfterStop, TestTimerStopStress, TestChan, TestTicker,
#            TestReset, TestTimerModifiedEarlier, TestAdjustTimers
#                                     Stop and Reset: their models do not
#                                     cancel the firings already armed (each
#                                     is a schedule of Go's in which Stop or
#                                     Reset came later), so stopped timers
#                                     fire, reset tickers keep their old
#                                     period, and a reset timer's old firing
#                                     blocks on its unbuffered channel (the
#                                     last three hang)
#            TestTimerGC              allocation counts: a model timer's
#                                     goroutine keeps it alive until it fires
#   sync     TestMutexMisuse          an Unlock of an unlocked Mutex: fatal's
#                                     model is stuck (gomodel.Stuck, which
#                                     blocks in gc) where Go ends the program
#            TestPool, TestPoolGC, TestPoolRelease
#                                     the GC clearing pools: the model of
#                                     Pool has no GC, its Get may return a
#                                     value Go's GC would have dropped
#            TestIssue40999           a deleted key collected: the model of
#                                     Map keeps every entry, a deletion is a
#                                     tombstone over the old one, so the
#                                     key's cleanup never runs (it hangs);
#                                     memory, not behaviour
#            TestMapRangeNoAllocations
#                                     allocation counts: the model's
#                                     mapGetRoot allocates a root before its
#                                     compare-and-swap, on every call
#   math     the tests of the functions over Exp or Log (TestExp, TestLog,
#            TestLog10, TestLog2, TestPow, TestCosh, TestSinh, TestTanh,
#            TestAcosh, TestGamma, TestLgamma, TestErfinv, TestErfcinv,
#            ExampleExp, ExampleCosh)  archExp always chooses some float64,
#                                     archLog does so outside the domain
#                                     documented in arch.go (ChooseUint64
#                                     returns 0 in gc). Floor, Ceil, Trunc
#                                     and Modf run in full. The rounding
#                                     models and archLog's precise branch are
#                                     also compared with the real assembly
#                                     and gc's ROUNDSD, without the overlay
#                                     (goose/model/difftests)
# internal/stringslite has no tests; bytes, internal/bytealg and internal/sync
# run in full.
# runtime, syscall: models that are choices (gomodel.Choose/ChooseUint64/ChooseString),
# whose Go bodies take one value (false, 0, ""): Frames.Next's frames are empty (no function,
# file or line), and prlimit1 neither reads nor sets a limit. log has no model (Printf and
# Println are trusted, as on lean) but runs with its dependencies' models (fmt's, runtime's).
# Run with their overlay (every package above runs with runtime's too):
#   syscall  TestPrlimitFileLimit     prlimit1's model leaves the limit unchanged
#            TestEnv, TestClearenv    Setenv/Clearenv, then Getenv: Getenv's model
#                                     reads the launch environment (envGet), which
#                                     no setter changes (in GooseLang a setter is
#                                     stuck)
#            TestDeathSignalSetuid    the child reports "start" with fmt.Println,
#                                     whose model (pp.doPrintln, included as a
#                                     dependency's) prints an empty string in gc
#   log      TestAll                  Println/Printf format through fmt's models,
#                                     which print an empty string in gc
#            TestCallDepth, ExampleLogger, ExampleLogger_Output
#                                     the file and line of Lshortfile come from
#                                     Frames.Next's model (empty)
#            TestFlagAndPrefixSetting, TestUTCFlag, TestOutput
#                                     a Logger's Print (Println) formats through
#                                     fmt.Append (Appendln), whose model
#                                     (pp.doPrint, pp.doPrintln; the overlay
#                                     includes log's dependencies' models)
#                                     prints an empty string in gc
#   os       TestReadAtNegativeOffset, TestWriteAtNegativeOffset (fmt.Sprint of the error),
#            TestExecutable, TestGetppid (the child prints with fmt.Print), Example*
#            (their output is fmt.Print*'s; testing reports them with fmt too), TestStatStdin
#            (the child prints with fmt.Println): fmt's models, included as os's
#            dependency's, print an empty string in gc; TestChown, TestFileChown,
#            TestLchown (t.Log of a []int: testing formats it with fmt.Sprintln, whose
#            model, pp.doPrintln, is stuck on a []int and blocks in gc); TestClearenv,
#            TestLookupEnv, TestUserCacheDirXDGConfigDirEnvVar,
#            TestUserConfigDirXDGConfigDirEnvVar (Setenv, Unsetenv or Clearenv, then
#            Getenv: syscall.Getenv's model reads the launch environment)
#   goose/model/runtime  TestEnv* (the environment evidence, env_test.go): run with
#            the overlay, it checks the model of Getenv and envGet's Go body
#   sort     Example* (fmt.Print* output; one hangs where fmt's model is stuck)
#   runtime/debug TestSetCrashOutput (the child's output is fmt's)
# runtime's own tests are not run. (os.runtime_args, syscall.runtime_envs, runtime.callers and
# internal/synctest are not models: trusted, with the runtime's real bodies under gc.)
#   fmt      only TestModelAlias (goose/model/fmt/testdata/alias): its models
#            (errorf, Fprintf, pp.doPrint, pp.doPrintln; Printf runs Fprintf) print an empty string where
#            the model printer's output is arbitrary (gomodel's Go bodies
#            choose 0) and block where it is stuck, so fmt's own tests of
#            Errorf, Fprint(f/ln), Printf and Sprint(ln) fail by design (and time
#            out). The model's evidence is the differential tests of
#            goose/model/fmt (go test ./model/fmt, run by go test
#            ./goose/...), which compare it with the real fmt, and
#            TestModelAlias, run here on the real fmt and on the models with
#            gomodel's choices driven (testdata/alias/gomodel_driven.go): the
#            printer's buffer seen through a slice a writer kept.
#
# The overlay of a package's import graph includes the whole-package models of
# internal/reflectlite (errors imports it) and reflect (encoding/json, imported
# by the syscall and os tests), whose reflection primitives
# (internal/reflectcore) have placeholder Go bodies that panic or block: the
# script runs these tests with real reflection and its internal/fmtsort
# client. The latter stops at the model's missing map operations. All three
# models have differential tests in goose/model/reflect/harness.
#
# runtime's models of GOMAXPROCS and NumCPU return 1 in gc builds. Many tests start that many
# goroutines, so with the models they would run one writer and miss lost updates: the script runs
# every test with the real functions (without runtime/debug.go's overlay). The models are still
# compiled, by the go build of runtime below.
#
# usage: etc/model-tests.sh
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
cd "$ROOT/goose"
go build -o "$OUT/goose" ./cmd/goose
keep_real() {
  python3 - "$1" "$(go env GOROOT)/src/internal/reflectlite/" "$(go env GOROOT)/src/reflect/" \
    "$(go env GOROOT)/src/internal/fmtsort/" \
    "$(go env GOROOT)/src/runtime/debug.go" "$(go env GOROOT)/src/runtime/zz_gomodel_debug.go" <<'PY'
import json, sys
path, drops = sys.argv[1], tuple(sys.argv[2:])
with open(path) as f:
    ov = json.load(f)
ov["Replace"] = {k: v for k, v in ov["Replace"].items() if not k.startswith(drops)}
with open(path, "w") as f:
    json.dump(ov, f, indent="\t")
PY
}
"$OUT/goose" model-overlay -configdir "$ROOT/Perennial/Code" -dir . -tags purego -o "$OUT/ov" \
  strings bytes errors internal/stringslite internal/bytealg internal/sync sync time math
keep_real "$OUT/ov/overlay.json"
# the choice models, in an overlay of their own
"$OUT/goose" model-overlay -configdir "$ROOT/Perennial/Code" -dir . -tags purego -o "$OUT/ovc" \
  runtime syscall log
cp "$OUT/ovc/overlay.json" "$OUT/ovc/all.json"
keep_real "$OUT/ovc/overlay.json"
# go vet does not find the overlay-added internal/gomodel (it changes into the package's directory)
run() { go test -vet=off -timeout 600s -overlay "$OUT/ov/overlay.json" -tags purego,goose "$@"; }
run strings -skip '^(TestSplit|ExampleSplit|TestBuilderGrow|TestBuilderAllocs|TestBuilderGrowSizeclasses|TestReplace|TestBuilderCopyPanic)$'
run errors -skip '^TestIs$'
run sync -skip '^(TestMutexMisuse|TestPool|TestPoolGC|TestPoolRelease|TestIssue40999|TestMapRangeNoAllocations)$'
# the models' own tests (goose/model/overlaytests: Cond.Wait without a signal blocks, ...)
run ./model/overlaytests/
run bytes internal/stringslite internal/bytealg internal/sync
# internal/sync's reference implementation with lockSlow's read after runtime_SemacquireMutex made
# arbitrary (a value the test chooses): two goroutines hold the mutex (why that read is an atomic
# load, goose/model/overlay/internal/sync/mutex.go; goose/model/overlaytests/testdata/row4)
python3 - "$(go env GOROOT)/src" "$OUT/ov/overlay.json" "$OUT" "$ROOT/goose/model/overlaytests/testdata/row4" <<'PY'
import json, sys
src, ov, out, tests = sys.argv[1:]
m = json.load(open(ov))["Replace"]
k = src + "/internal/sync/mutex.go"
line = "old = atomic.LoadInt32(&m.state) // REFERENCE:"
code = open(m[k]).read()
assert code.count(line) == 1, k
open(out + "/mutex_row4.go", "w").write(code.replace(line, "old = row4Read(m) //"))
m[k] = out + "/mutex_row4.go"
for f in ["row4_export_test.go", "row4_ext_test.go"]:
    m[src + "/internal/sync/zz_" + f] = tests + "/" + f
json.dump({"Replace": m}, open(out + "/ov-row4.json", "w"))
PY
go test -vet=off -timeout 120s -overlay "$OUT/ov-row4.json" -tags purego,goose -run '^TestRow4ArbitraryBreaksExclusion$' -v internal/sync
# internal/sync's reference implementation under contention, with the models of runtime_canSpin and
# runtime_nanotime driven at random within what they allow, so that it spins and reaches starvation
# mode (goose/model/overlaytests/testdata/driven)
python3 - "$(go env GOROOT)/src" "$OUT/ov/overlay.json" "$OUT" "$ROOT/goose/model/overlaytests/testdata/driven" <<'PY'
import json, sys
src, ov, out, tests = sys.argv[1:]
m = json.load(open(ov))["Replace"]
k = src + "/internal/sync/runtime.go"
code = open(m[k]).read()
subs = [("func runtime_canSpin(i int) bool {\n\treturn gomodel.Choose()\n}",
         "func runtime_canSpin(i int) bool {\n\treturn drivenCanSpin(i)\n}"),
        ("func runtime_nanotime() int64 {\n\treturn int64(gomodel.ChooseUint64())\n}",
         "func runtime_nanotime() int64 {\n\treturn drivenNanotime()\n}"),
        ("func runtime_Semrelease(s *uint32, handoff bool, skipframes int) {\n",
         "func runtime_Semrelease(s *uint32, handoff bool, skipframes int) {\n\tif handoff {\n\t\tdrivenHandoffs.Add(1)\n\t}\n")]
for a, b in subs:
    assert code.count(a) == 1, (k, a)
    code = code.replace(a, b)
open(out + "/runtime_driven.go", "w").write(code)
m[k] = out + "/runtime_driven.go"
for f in ["driven_export_test.go", "driven_ext_test.go"]:
    m[src + "/internal/sync/zz_" + f] = tests + "/" + f
json.dump({"Replace": m}, open(out + "/ov-driven.json", "w"))
PY
go test -vet=off -timeout 300s -overlay "$OUT/ov-driven.json" -tags purego,goose -run '^TestMutexContentionDriven$' -v internal/sync
run time -skip '^(TestAfterStop|TestTimerStopStress|TestChan|TestTicker|TestReset|TestTimerModifiedEarlier|TestAdjustTimers|TestTimerGC)$'
run math -skip '^(TestExp|TestLog|TestLog10|TestLog2|TestPow|TestCosh|TestSinh|TestTanh|TestAcosh|TestGamma|TestLgamma|TestErfinv|TestErfcinv|ExampleExp|ExampleCosh)$'
# the differential tests, without the overlay: the real assembly against the models' bodies
# (math's internal symbols by linkname, which -checklinkname=0 allows)
go test -vet=off -tags difftests -ldflags=-checklinkname=0 ./model/difftests/
runc() { go test -vet=off -timeout 600s -overlay "$OUT/ovc/overlay.json" -tags purego,goose "$@"; }
runc syscall -skip '^(TestPrlimitFileLimit|TestDeathSignalSetuid|TestEnv|TestClearenv)$'
runc log -skip '^(TestAll|TestCallDepth|ExampleLogger|ExampleLogger_Output|TestFlagAndPrefixSetting|TestUTCFlag|TestOutput)$'
runc os -skip '^(TestReadAtNegativeOffset|TestWriteAtNegativeOffset|TestExecutable|TestGetppid|TestStatStdin|TestChown|TestFileChown|TestLchown|TestClearenv|TestLookupEnv|TestUserCacheDirXDGConfigDirEnvVar|TestUserConfigDirXDGConfigDirEnvVar|Example.*)$'
runc ./model/runtime/ -run '^TestEnv'
runc sort -skip '^Example.*$'
runcdebug() { runc runtime/debug -skip '^TestSetCrashOutput$'; }
runcdebug
# every model of runtime compiles, those left out above too
go build -overlay "$OUT/ovc/all.json" -tags purego,goose runtime internal/synctest
# fmt: TestModelAlias, on the real fmt, then on its models with the driven gomodel
"$OUT/goose" model-overlay -configdir "$ROOT/Perennial/Code" -dir . -tags purego -o "$OUT/ovfmt" fmt
keep_real "$OUT/ovfmt/overlay.json"
ALIAS="$ROOT/goose/model/fmt/testdata/alias"
python3 - "$(go env GOROOT)/src" "$ALIAS" "$OUT/ovfmt/overlay.json" "$OUT" <<'PY'
import json, sys
src, alias, ov, out = sys.argv[1:]
tests = {src + "/fmt/zz_alias_test.go": alias + "/alias_test.go",
         src + "/fmt/zz_alias_goose_test.go": alias + "/alias_goose_test.go"}
json.dump({"Replace": tests}, open(out + "/alias-real.json", "w"))
m = json.load(open(ov))["Replace"]
# fmt's models only: the overlay also splices the models of fmt's dependencies (sync.Pool's and
# internal/sync's consume gomodel choices too), which this test leaves real
m = {k: v for k, v in m.items()
     if k.startswith(src + "/fmt/") or k.startswith(src + "/internal/gomodel/")}
gm = src + "/internal/gomodel/zz_gomodel_gomodel.go"
assert gm in m, gm
m[gm] = alias + "/gomodel_driven.go"
m.update(tests)
json.dump({"Replace": m}, open(out + "/alias-model.json", "w"))
PY
go test -vet=off -timeout 300s -overlay "$OUT/alias-real.json" -run '^TestModelAlias$' fmt
run_alias() { go test -vet=off -timeout 300s -overlay "$OUT/alias-model.json" -tags purego,goose -run '^TestModelAlias$' fmt; }
run_alias
# internal/gomodel.Exit's Go body (syscall.Exit, by a go:linkname to its symbol): under the overlay
# of crypto/rand, with the sysrand.Read model's exit branch taken, the program ends with status 2
# after "before", running no deferred function, no recover and nothing after Read
"$OUT/goose" model-overlay -configdir "$ROOT/Perennial/Code" -dir . -tags purego -o "$OUT/ovrand" crypto/rand
keep_real "$OUT/ovrand/overlay.json"
mkdir -p "$OUT/exitprog"
cat > "$OUT/exitprog/main.go" <<'GO'
package main

import "crypto/rand"

func main() {
	defer println("deferred")
	defer func() { println("recovered", recover() != nil) }()
	println("before")
	rand.Read(make([]byte, 16))
	println("returned")
}
GO
printf 'module e\n\ngo 1.26\n' > "$OUT/exitprog/go.mod"
python3 - "$(go env GOROOT)/src" "$OUT/ovrand/overlay.json" "$OUT" <<'PY'
import json, sys
src, ov, out = sys.argv[1:]
m = json.load(open(ov))["Replace"]
k = src + "/crypto/internal/sysrand/rand.go"
model = open(m[k]).read()
assert model.count("if gomodel.Choose() {") == 1, k
open(out + "/sysrand_exit.go", "w").write(model.replace("if gomodel.Choose() {", "if true {"))
m[k] = out + "/sysrand_exit.go"
json.dump({"Replace": m}, open(out + "/ovrand-exit.json", "w"))
PY
(cd "$OUT/exitprog" && GOFLAGS= go build -tags purego,goose -overlay "$OUT/ovrand-exit.json" -o "$OUT/exitprog/e" .)
status=0; "$OUT/exitprog/e" > "$OUT/exitprog/out" 2>&1 || status=$?
[ "$status" = 2 ] && [ "$(cat "$OUT/exitprog/out")" = before ] || {
  echo "model-tests: gomodel.Exit: status $status, output:"; cat "$OUT/exitprog/out"; exit 1; }
echo "model-tests: ok"
