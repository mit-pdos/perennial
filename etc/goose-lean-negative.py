#!/usr/bin/env python3
"""Check that Lean goose refuses what goose refuses: goose's negative tests.

For each package of goose/testdata/negative-tests whose source has an `ERROR <message>`
comment (goose's TestNegativeExamples expects goose to refuse it with an error containing
<message>, at that line), export it with goose-ast (its own directory as the config and module
directory, as the test loads it) and run goose-lean on the export: it must fail, and its error
must contain <message>. Prints one line per test and exits 1 if any test fails.

Usage (from the repository root, with the pinned Go first on PATH):

    etc/goose-lean-negative.py [--goose-lean PATH] [TEST...]
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from os import path

ROOT = path.dirname(path.dirname(path.abspath(__file__)))
TESTS = path.join(ROOT, "goose/testdata/negative-tests")


def expected(d):
    """The (line, message) of the test's ERROR comment, or None."""
    for f in sorted(os.listdir(d)):
        if not f.endswith(".go"):
            continue
        for i, line in enumerate(open(path.join(d, f)), 1):
            m = re.search(r"ERROR ?(.*)", line)
            if m:
                return f, i, m.group(1).strip()
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--goose-lean", default=path.join(ROOT, ".lake/build/bin/goose-lean"))
    ap.add_argument("tests", nargs="*")
    args = ap.parse_args()
    tmp = tempfile.mkdtemp(prefix="goose-lean-negative-")
    goose_ast = path.join(tmp, "goose-ast")
    subprocess.run(["go", "build", "-o", goose_ast, "./cmd/goose-ast"], cwd=path.join(ROOT, "goose"), check=True)
    names = args.tests or sorted(os.listdir(TESTS))
    failed = 0
    for name in names:
        d = path.join(TESTS, name)
        if not path.isdir(d):
            continue
        exp = expected(d)
        if exp is None:
            continue
        f, line, msg = exp
        out = path.join(tmp, name)
        r = subprocess.run([goose_ast, "-out", path.join(out, "src"), "-configdir", d, "-dir", d, "."],
                           capture_output=True, text=True)
        if r.returncode != 0:
            # goose-ast refuses it as goose's loader does (load or config errors)
            verdict = "ok (exporter)" if msg in r.stderr else "FAIL (exporter error without the message)"
            detail = r.stderr.strip().splitlines()[-1:] if "FAIL" in verdict else []
        else:
            exports = [path.join(dp, x) for dp, _, xs in os.walk(path.join(out, "src")) for x in xs if x.endswith(".lean")]
            r = subprocess.run([args.goose_lean, "-out", path.join(out, "code")] + exports,
                               capture_output=True, text=True)
            if r.returncode == 0:
                verdict, detail = "FAIL (Lean goose accepts it)", []
            elif msg in r.stderr:
                verdict, detail = "ok", []
            else:
                verdict, detail = "FAIL (another error)", r.stderr.strip().splitlines()[:2]
        if verdict.startswith("FAIL"):
            failed += 1
        print(f"{verdict:44} {name}: expected {f}:{line}: {msg[:90]}")
        for l in detail:
            print("    " + l[:220])
    print(f"{len([n for n in names if path.isdir(path.join(TESTS, n)) and expected(path.join(TESTS, n))]) - failed} ok, {failed} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
