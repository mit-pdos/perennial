#!/usr/bin/env python3
"""Prove Lean goose's translations equal to the Go translator's.

Both translators are kept: the Go translator writes Perennial/Code, which the proofs
use, and Lean goose (`Perennial.Goose.translate`) translates the same packages from
their exports, Perennial/GoSource (goose-ast, written by
`etc/update-goose-new.py`). For each package with a Code file, this writes
Perennial/Goose/Equiv/<path>.lean: for each function both translate, the theorem
that the denotation of Lean goose's translation is the Go translator's `.impl` (of a
function `F`, a method `T.M`, or the variant `F'deferred` of a function that recovers),

    theorem goose_F : ∀ (T0 ... : go.GoType),
      Out.implOf (translateFunc src "F") [T0, ...] = .ok (F.impl T0 ...)

checked by the kernel (`kernel_rfl`), and, in a comment, each function Lean goose
does not translate yet with the reason. Perennial/Goose/Equiv.lean imports them
all.

Usage (from the repository root):

    etc/goose-lean-equiv.py [--build]

after etc/update-goose-new.py (which exports the packages it translates); with
--export, it first runs `etc/update-goose-new.py --export-ast` with the remaining
arguments (--goose-examples, --std-lib, --all DIR, ...).
"""

import argparse
import glob
import os
import re
import subprocess
import sys
import tempfile
from os import path

ROOT = path.dirname(path.dirname(path.abspath(__file__)))
SRC_ROOT = path.join(ROOT, "Perennial/GoSource")
EQUIV_ROOT = path.join(ROOT, "Perennial/Goose/Equiv")


def go_ident_path(p):
    return p.replace(".", "_").replace("-", "_")


def namespace_of(pkg_path):
    return go_ident_path(pkg_path).replace("/", ".")


def run(cmd, **kw):
    print("+", " ".join(cmd), file=sys.stderr)
    return subprocess.run(cmd, check=True, **kw)


def lean_env():
    env = dict(os.environ)
    env["PATH"] = path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    return env


def quote(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def source_modules():
    mods = []
    for dirpath, _, files in os.walk(SRC_ROOT):
        for f in files:
            if f.endswith(".lean"):
                rel = path.relpath(path.join(dirpath, f), ROOT)[: -len(".lean")]
                mods.append(rel.replace("/", "."))
    return sorted(mods)


def code_files(pkg_path):
    """The package's Code file and its chunks, if git tracks it (a package translated
    but not checked in, such as one of a project not yet used, gets no module)."""
    base = path.join(ROOT, "Perennial/Code", go_ident_path(pkg_path))
    if not path.isfile(base + ".lean") or subprocess.run(
            ["git", "ls-files", "--error-unmatch", base + ".lean"], cwd=ROOT,
            capture_output=True).returncode != 0:
        return []
    return [base + ".lean"] + sorted(glob.glob(path.join(base, "chunk*.lean")))


def translations(mods, env):
    """For each exported package: the functions Lean goose translates (with their
    numbers of type parameters) and the declarations it does not, with why."""
    lines = ["import Perennial.Goose.Translate"] + [f"import {m}" for m in mods]
    lines += ["open Perennial.Goose", "set_option maxRecDepth 100000"]
    for m in mods:
        lines += [
            "#eval show IO Unit from do",
            f"  let src := {m}.pkg",
            "  let r := translate src",
            '  IO.println s!"@@PKG\\t{src.path}"',
            '  for f in r.pkg.funcs do IO.println s!"@@OK\\t{f.name}\\t{f.typeParams.length}"',
            '  for (n, e) in r.failures do IO.println s!"@@FAIL\\t{n}\\t{e}"',
        ]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        script = f.name
    r = subprocess.run(["lake", "env", "lean", script], cwd=ROOT, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"Lean goose failed ({script}):\n{r.stdout[-4000:]}{r.stderr[-2000:]}")
    os.unlink(script)
    pkgs, cur = {}, None
    for line in r.stdout.splitlines():
        parts = line.split("\t")
        if parts[0] == "@@PKG":
            cur = pkgs[parts[1]] = {"ok": [], "fail": []}
        elif parts[0] == "@@OK":
            cur["ok"].append((parts[1], int(parts[2])))
        elif parts[0] == "@@FAIL":
            cur["fail"].append((parts[1], parts[2] if len(parts) > 2 else ""))
    return pkgs


def write_equiv(pkg_path, t):
    """Write the equivalence module of the package; its module name, or None."""
    files = code_files(pkg_path)
    out_file = path.join(EQUIV_ROOT, go_ident_path(pkg_path) + ".lean")
    if not files:
        return None
    code = "\n".join(open(f).read() for f in files)
    # the Lean names of the Go translator's implementations, by Go name
    impls = {}
    for m in re.finditer(r"^noncomputable def (\S+)\.impl \[GooseExts\] \[GoGlobalContext\]", code, re.M):
        lean = m.group(1)
        # a function F, a method T.M, or the variant F'deferred of a recovering one
        impls[lean.replace("«", "").replace("»", "")] = lean
    proved = [(n, k) for n, k in t["ok"] if n in impls]
    if not proved:
        if path.exists(out_file):
            os.unlink(out_file)
        return None

    ns = namespace_of(pkg_path)
    src_mod = "Perennial.GoSource." + ns
    lines = [
        f"-- autogenerated by etc/goose-lean-equiv.py from {pkg_path}",
        "-- Each theorem: Lean goose's translation of the function denotes the `.impl` the Go",
        "-- translator wrote. The functions Lean goose does not translate yet are listed below.",
        "module", "",
        "public import Perennial.Goose.Translate",
        "public import Perennial.Goose.Denote",
        "public import Perennial.Goose.KernelRfl",
        f"public import {src_mod}",
        f"public import Perennial.Code.{ns}", "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 100000", "",
        f"namespace Perennial.{ns}", "",
        "open Perennial.Goose", "",
        "variable [GooseExts] [GoGlobalContext]", "",
        f"local notation \"src\" => {src_mod}.pkg", "",
    ]
    thms = set()
    for name, k in proved:
        binders = [f"«T{i}»" for i in range(k)]
        quant = f"∀ ({' '.join(binders)} : go.GoType), " if binders else ""
        impl = f"({impls[name]}.impl {' '.join(binders)})" if binders else f"{impls[name]}.impl"
        thm = "goose_" + re.sub(r"[^A-Za-z0-9_]", "_", name)
        while thm in thms:
            thm += "'"
        thms.add(thm)
        lines.append(f"theorem {thm} : {quant}Out.implOf (translateFunc src {quote(name)}) "
                     f"[{', '.join(binders)}] = .ok {impl} := by")
        lines.append(("  intros; " if binders else "  ") + "kernel_rfl")
        lines.append("")
    missing = [(n, why) for n, why in t["fail"] if n in impls]
    lines.append(f"/-! The Go translator's functions Lean goose does not translate yet ({len(missing)}):")
    for name, why in missing:
        lines.append(f"* {name}: {why}")
    lines.append("-/")
    lines.append("")
    lines.append(f"end Perennial.{ns}")
    os.makedirs(path.dirname(out_file), exist_ok=True)
    with open(out_file, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{pkg_path}: {len(proved)} proved equal, {len(missing)} not translated by Lean goose",
          file=sys.stderr)
    return "Perennial.Goose.Equiv." + ns


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--build", action="store_true", help="build the equivalence modules")
    ap.add_argument("--export", action="store_true", help="first export the packages (other flags: update-goose-new.py's)")
    args, rest = ap.parse_known_args()
    env = lean_env()
    if args.export:
        run([sys.executable, path.join(ROOT, "etc/update-goose-new.py"), "--export-ast", SRC_ROOT] + rest, cwd=ROOT)
    elif rest:
        ap.error(f"unknown arguments {rest} (without --export)")
    mods = source_modules()
    run(["lake", "build", "Perennial.Goose.Translate"] + mods, cwd=ROOT, env=env)
    pkgs = translations(mods, env)
    equivs = sorted(filter(None, (write_equiv(p, t) for p, t in pkgs.items())))
    # remove the modules of packages no longer exported
    keep = {path.join(ROOT, m.replace(".", "/") + ".lean") for m in equivs}
    for dirpath, _, files in os.walk(EQUIV_ROOT):
        for f in files:
            if path.join(dirpath, f) not in keep:
                os.unlink(path.join(dirpath, f))
    index = path.join(ROOT, "Perennial/Goose/Equiv.lean")
    with open(index, "w") as f:
        f.write("-- autogenerated by etc/goose-lean-equiv.py: the equivalence of Lean goose and the\n"
                "-- Go translator, on every function both translate\n"
                "module\n\n" + "".join(f"public import {m}\n" for m in equivs))
    n = sum(1 for _ in equivs)
    print(f"{n} equivalence modules; index {path.relpath(index, ROOT)}", file=sys.stderr)
    if args.build:
        run(["lake", "build", "Perennial.Goose.Equiv"], cwd=ROOT, env=env)


if __name__ == "__main__":
    main()
