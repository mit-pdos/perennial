#!/usr/bin/env python3
"""Compare Lean goose with the Go translator, declaration by declaration.

The switch to Lean goose (docs/design/goose-in-lean.md, "Switching to Lean goose")
requires that, for every package etc/update-goose-new.py translates, the
declarations Lean goose derives are the Go translator's, token for token: then no
proof can tell them apart. This script measures how far that holds:

1. export every package of etc/update-goose-new.py with goose-ast
   (`update-goose-new.py --export-ast`), with the same directories, build tags and
   goose configs, to Perennial/GoSource;
2. run Lean goose (`Perennial.Goose.translate`) on each, and print the commands
   `goose_derive` would elaborate for what it translates (`Perennial.Goose.Emit`);
3. compare them with the declarations of the package's Perennial/Code file (the Go
   translator's output: run etc/update-goose-new.py first if it may be stale),
   ignoring whitespace and doc comments.

Each Go declaration is `same` (Lean goose emits it identically), `differs` (Lean
goose emits a different one of the same name) or `missing`. A package is done
when every declaration is `same`. The report (--report, default
goose-lean-diff.txt in the scratch directory given) lists every package, the
reasons Lean goose stops on each missing function, and each differing
declaration.

Usage (from the repository root, with the pinned Go first on PATH):

    etc/goose-lean-diff.py --all ../goose-projs [--report FILE] [--no-export]

The flags other than --report and --no-export are passed to update-goose-new.py
(--goose-examples, --std-lib, --all DIR, ...).
"""

import argparse
import collections
import difflib
import glob
import os
import re
import subprocess
import sys
import tempfile
from os import path

ROOT = path.dirname(path.dirname(path.abspath(__file__)))
SRC_ROOT = path.join(ROOT, "Perennial/GoSource")


def go_ident_path(p):
    return p.replace(".", "_").replace("-", "_")


def lean_env():
    env = dict(os.environ)
    env["PATH"] = path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    return env


def run(cmd, **kw):
    print("+", " ".join(cmd), file=sys.stderr)
    return subprocess.run(cmd, check=True, **kw)


# A declaration of a generated file: its kind and name, and its text, normalized.
DECL_START = re.compile(
    r"^(?:@\[[^\]]*\] )?(?:noncomputable )?(def|abbrev|instance|class|structure|opaque|axiom|attribute|theorem|inductive)\s+(\S+)",
)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def decls_of(text):
    """The declarations of generated Lean text, by (kind, name), normalized."""
    out = {}
    cur = None
    for line in strip_comments(text).splitlines():
        m = DECL_START.match(line)
        if m or re.match(r"^(namespace|end|section|noncomputable section|set_option|open|public|module|@\[expose\])\b", line):
            cur = None
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == "attribute":
                name = "attribute " + name
            cur = (kind, name)
            out[cur] = []
        if cur is not None:
            out[cur].append(line)
    return {k: " ".join(" ".join(v).split()) for k, v in out.items()}


def code_text(pkg_path):
    """The Go translator's output for the package: its Code file, or its chunks."""
    base = path.join(ROOT, "Perennial/Code", go_ident_path(pkg_path))
    files = [base + ".lean"] if path.isfile(base + ".lean") else sorted(glob.glob(path.join(base, "chunk*.lean")))
    return "\n".join(open(f).read() for f in files) if files else None


def source_modules():
    mods = []
    for dirpath, _, files in os.walk(SRC_ROOT):
        for f in files:
            if f.endswith(".lean"):
                rel = path.relpath(path.join(dirpath, f), ROOT)[: -len(".lean")]
                mods.append(rel.replace("/", "."))
    return sorted(mods)


def lean_outputs(mods, env):
    """Run Lean goose and the emitter on every exported package."""
    lines = ["import Perennial.Goose.Translate", "import Perennial.Goose.Emit"]
    lines += [f"import {m}" for m in mods]
    lines += ["open Perennial.Goose", "set_option maxRecDepth 100000"]
    for m in mods:
        ns = m
        lines += [
            "#eval show IO Unit from do",
            f"  let src := {ns}.pkg",
            "  let r := translate src",
            "  let p := { r.pkg with name := src.name, imports := src.imports.map fun i => { path := i.path, name := i.name } }",
            '  IO.println s!"@@PKG\\t{src.path}\\t{r.failures.length}"',
            "  for (n, e) in r.failures do IO.println s!\"@@FAIL\\t{n}\\t{e}\"",
            "  for f in r.pkg.funcs do IO.println s!\"@@OK\\t{f.name}\"",
            '  for c in Emit.package p "tr" do IO.println "@@CMD"; IO.println c',
        ]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        script = f.name
    r = subprocess.run(["lake", "env", "lean", script], cwd=ROOT, env=env,
                       capture_output=True, text=True)
    if r.returncode != 0:
        errs = [l for l in r.stdout.splitlines() if not l.startswith("@@")]
        sys.exit(f"Lean goose failed ({script}):\n" + "\n".join(errs[-40:]) + r.stderr[-2000:])
    out = r.stdout
    os.unlink(script)
    pkgs = {}
    cur = None
    for line in out.split("\n"):
        if line.startswith("@@PKG\t"):
            _, p, _ = line.split("\t")
            cur = pkgs[p] = {"fail": {}, "ok": [], "cmds": []}
        elif line.startswith("@@FAIL\t"):
            _, n, e = (line.split("\t", 2) + [""])[:3]
            cur["fail"][n] = e
        elif line.startswith("@@OK\t"):
            cur["ok"].append(line.split("\t", 1)[1])
        elif line == "@@CMD":
            cur["cmds"].append([])
        elif cur is not None and cur["cmds"]:
            cur["cmds"][-1].append(line)
    return pkgs


def go_name(decl_name):
    """The Go function name of an `.impl` declaration (`f.impl`, `«f».impl`, `f'.impl`)."""
    n = decl_name[: -len(".impl")].replace("«", "").replace("»", "")
    return n[:-1] if n.endswith("'") else n


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--report", default=None)
    ap.add_argument("--no-export", action="store_true", help="use the exports already in Perennial/GoSource")
    args, rest = ap.parse_known_args()
    env = lean_env()

    if not args.no_export:
        run([sys.executable, path.join(ROOT, "etc/update-goose-new.py"), "--export-ast", SRC_ROOT] + rest,
            cwd=ROOT)
    mods = source_modules()
    run(["lake", "build", "Perennial.Goose.Translate", "Perennial.Goose.Emit"] + mods, cwd=ROOT, env=env)
    pkgs = lean_outputs(mods, env)

    totals = collections.Counter()
    reasons = collections.Counter()
    rows, diffs = [], []
    for p in sorted(pkgs):
        code = code_text(p)
        if code is None:
            continue  # not a package the Go translator translates
        go = decls_of(code)
        lean = decls_of("\n".join("\n".join(c) for c in pkgs[p]["cmds"]))
        st = collections.Counter()
        for k, text in go.items():
            impl = k[0] in ("def", "opaque") and k[1].endswith(".impl")
            kind = "impl" if impl else "other"
            if k in lean and lean[k] == text:
                st[kind + " same"] += 1
            elif k in lean:
                st[kind + " differs"] += 1
                diffs.append((p, k, text, lean[k]))
            else:
                st[kind + " missing"] += 1
                if impl and k[0] == "def":
                    r = pkgs[p]["fail"].get(go_name(k[1]), "not exported (a method, or named differently)")
                    reasons[re.sub(r"\d+", "N", r)[:100]] += 1
                elif impl:
                    reasons["(trusted or axiomatized: opaque .impl; the config is not an input yet)"] += 1
        totals.update(st)
        done = all(v == 0 for k, v in st.items() if not k.endswith("same"))
        rows.append((p, st, done))

    out = []
    out.append(f"packages: {len(rows)}, done: {sum(1 for r in rows if r[2])}")
    for kind in ("impl", "other"):
        out.append(f"{kind:5}: same {totals[kind + ' same']}, differs {totals[kind + ' differs']}, "
                   f"missing {totals[kind + ' missing']}")
    out.append("")
    out.append("Why Lean goose does not translate a function the Go translator translates:")
    for r, c in reasons.most_common():
        out.append(f"{c:6}  {r}")
    out.append("")
    out.append("Packages (impl same/differs/missing; other same/differs/missing):")
    for p, st, done in rows:
        out.append(f"  {'DONE ' if done else '     '}{p}: impl {st['impl same']}/{st['impl differs']}/{st['impl missing']}; "
                   f"other {st['other same']}/{st['other differs']}/{st['other missing']}")
    out.append("")
    out.append(f"Differing declarations ({len(diffs)}):")
    for p, k, g, l in diffs:
        out.append(f"--- {p}: {k[0]} {k[1]}")
        out += ["    " + d for d in difflib.unified_diff(g.split(" "), l.split(" "), "go", "lean", n=3, lineterm="")][:40]
    report = "\n".join(out) + "\n"
    rpath = args.report or path.join(tempfile.gettempdir(), "goose-lean-diff.txt")
    with open(rpath, "w") as f:
        f.write(report)
    print("\n".join(out[: out.index("Packages (impl same/differs/missing; other same/differs/missing):")]))
    print(f"full report: {rpath}")


if __name__ == "__main__":
    main()
