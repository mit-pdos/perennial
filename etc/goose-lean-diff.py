#!/usr/bin/env python3
"""Compare Lean goose's generated files with the Go translator's, byte for byte.

The switch to Lean goose (docs/design/goose-in-lean.md, "Switching to Lean goose")
requires that, for every package the Go translator translates, the file Lean goose
generates (`Perennial.Goose.translateFile`, printed by `Out.Package.file`) is the Go
translator's, byte for byte. This script measures how far that holds:

1. (unless --no-export) export every package of etc/update-goose-new.py with goose-ast
   (`update-goose-new.py --export-ast`), with the same directories, build tags and goose
   configs, to the source root (default Perennial/GoSource);
2. run Lean goose on each export and print its file;
3. compare it with the package's Code file (the Go translator's output: run
   etc/update-goose-new.py first if it may be stale).

A package is `identical` when the two files are equal. For the others, the report splits
both files into declarations (a line at column 0 after a blank line that starts a Lean
command) and lists each declaration that differs (with its first differing line), is
missing from Lean goose's file, or is extra, counted by kind (`impl`, `name`, `type`,
`class`, ...), and the reasons Lean goose gives for the functions it does not translate.

Usage (from the repository root):

    etc/goose-lean-diff.py [--no-export] [--src-root DIR] [--code-root DIR] [--module-prefix M]
                           [--report FILE] [--lake CMD] [--only PKG...] [update-goose-new.py flags]

--src-root/--module-prefix name the exports (another project's, such as etcd-grove's
`GoSource` exports) and --code-root the Go translator's files to compare with (default
Perennial/Code). --lake runs Lean with another lake (e.g. /shared/tmp/vm/vmlake to run on
the build VM).
"""

import argparse
import collections
import os
import re
import shlex
import subprocess
import sys
import tempfile
from os import path

ROOT = path.dirname(path.dirname(path.abspath(__file__)))


def go_ident_path(p):
    return p.replace(".", "_").replace("-", "_")


def run(cmd, **kw):
    print("+", " ".join(cmd), file=sys.stderr)
    return subprocess.run(cmd, check=True, **kw)


def lean_env():
    env = dict(os.environ)
    env["PATH"] = path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    return env


def source_modules(src_root, prefix):
    mods = []
    for dirpath, _, files in os.walk(src_root):
        for f in files:
            if f.endswith(".lean"):
                rel = path.relpath(path.join(dirpath, f), src_root)[: -len(".lean")]
                mods.append(prefix + "." + rel.replace("/", "."))
    return sorted(mods)


def code_files(code_root, pkg_path):
    """The Go translator's file(s) for the package: the module, and its chunks, by name."""
    base = path.join(code_root, go_ident_path(pkg_path))
    out = {}
    if path.isfile(base + ".lean"):
        out[""] = open(base + ".lean").read()
    if path.isdir(base):
        for f in sorted(os.listdir(base)):
            if re.fullmatch(r"chunk\d+\.lean", f):
                out[f[: -len(".lean")]] = open(path.join(base, f)).read()
    return out


def lean_outputs(mods, lake, env, batch, prefix="Perennial.GoSource"):
    """Lean goose's file for each export: {pkg path: {"file": text, "fail": [(name, why)]}}."""
    out = {}
    for i in range(0, len(mods), batch):
        part = mods[i:i + batch]
        lines = ["import Perennial.Goose.TranslateFile", "import Perennial.Goose.File"]
        lines += [f"import {m}" for m in part]
        lines += ["open Perennial.Goose", "set_option maxRecDepth 100000"]
        for m in part:
            lines += [
                "#eval show IO Unit from do",
                f"  let src := Perennial.GoSource.{m[len(prefix) + 1:]}.pkg",
                "  let r := translateFile src",
                '  IO.println s!"@@PKG\\t{src.path}"',
                '  for (n, e) in r.failures do IO.println s!"@@FAIL\\t{n}\\t{(e.replace "\\n" " ")}"',
                "  for (name, text) in r.pkg.files do",
                '    IO.println s!"@@FILE\t{name}"',
                "    IO.print text",
                '    IO.println ""',
                '    IO.println "@@END"',
            ]
        d = path.join(ROOT, ".goose-lean-diff")
        os.makedirs(d, exist_ok=True)
        script = path.join(d, f"run{i // batch}.lean")
        with open(script, "w") as f:
            f.write("\n".join(lines) + "\n")
        # output to files, not pipes: a remote lake (vmlake) may leave a process holding a
        # pipe open after it exits
        with open(script + ".out", "w") as fo, open(script + ".err", "w") as fe:
            r = subprocess.run(lake + ["env", "lean", path.relpath(script, ROOT)], cwd=ROOT, env=env,
                               stdout=fo, stderr=fe)
        r.stdout, r.stderr = open(script + ".out").read(), open(script + ".err").read()
        if r.returncode != 0 and "@@PKG" not in r.stdout:
            sys.exit(f"Lean goose failed ({script}):\n{r.stdout[-4000:]}{r.stderr[-2000:]}")
        cur, buf = None, None
        for line in r.stdout.split("\n"):
            if buf is not None:
                if line == "@@END":
                    cur["files"][fname] = "\n".join(buf)
                    buf = None
                else:
                    buf.append(line)
            elif line.startswith("@@PKG\t"):
                cur = out[line.split("\t", 1)[1]] = {"fail": [], "files": {}}
            elif line.startswith("@@FAIL\t"):
                _, n, e = (line.split("\t", 2) + [""])[:3]
                cur["fail"].append((n, e))
            elif line.startswith("@@FILE"):
                fname = line[len("@@FILE\t"):] if "\t" in line else ""
                buf = []
        if r.returncode != 0:
            print(f"warning: lean exited {r.returncode} on {script}:\n{r.stderr[-2000:]}", file=sys.stderr)
    return out


CMD = re.compile(r"^(?:/--.*?-/\n)?(?:@\[[^\]]*\] )?(?:noncomputable )?"
                 r"(def|abbrev|instance|class|structure|opaque|axiom|attribute|theorem|inductive|namespace|end)\s+(\S+)", re.S)


def expand_comment_tabs(src, p=""):
    """etcd-grove's etc/goose.py expand_comment_tabs, on one file's text: the tabs in its
    comments (`/- … -/`, nested, and `--` to the end of the line) replaced by four spaces (a
    post-processing step of some projects' translations, whichever translator wrote them)."""
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        if not depth and src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = src[i:j + 1]
            if "\t" in seg:
                sys.exit(f"a tab in a string literal in {p}")
            out.append(seg)
            i = j + 1
            continue
        if src.startswith("/-", i):
            depth += 1
            out.append("/-")
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            out.append("-/")
            i += 2
            continue
        if not depth and src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(src[i:j].replace("\t", "    "))
            i = j
            continue
        c = src[i]
        if c == "\t":
            if not depth:
                sys.exit(f"a tab outside a comment in {p}")
            c = "    "
        out.append(c)
        i += 1
    return "".join(out)


def kind_of(kind, name, text):
    if kind == "def" and name.endswith(".impl"):
        return "impl"
    if kind == "def" and "GoString :=" in text.split("\n")[0 if not text.startswith("/--") else -1]:
        return "name"
    if kind in ("def", "opaque") and (name.endswith(".ty") or "go.GoType" in text.split(":=")[0]):
        return "type"
    if kind == "class":
        return "class"
    if kind == "structure":
        return "structure"
    return kind


def decls_of(text):
    """The declarations of a generated file: blocks separated by blank lines, keyed by their
    command and name (numbered if repeated)."""
    blocks = re.split(r"\n\n(?=\S)", text)
    out = collections.OrderedDict()
    for b in blocks:
        m = CMD.match(b)
        key = (m.group(1), m.group(2)) if m else ("text", b.split("\n", 1)[0][:60])
        k, n = key, 1
        while k in out:
            n += 1
            k = (key[0], f"{key[1]}#{n}")
        out[k] = b
    return out


def first_diff(a, b):
    al, bl = a.split("\n"), b.split("\n")
    for i, (x, y) in enumerate(zip(al, bl)):
        if x != y:
            return i + 1, x, y
    return min(len(al), len(bl)) + 1, "\n".join(al[len(bl):])[:200], "\n".join(bl[len(al):])[:200]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--report", default=None)
    ap.add_argument("--no-export", action="store_true", help="use the exports already in the source root")
    ap.add_argument("--src-root", default=path.join(ROOT, "Perennial/GoSource"))
    ap.add_argument("--module-prefix", default="Perennial.GoSource")
    ap.add_argument("--code-root", default=path.join(ROOT, "Perennial/Code"))
    ap.add_argument("--lake", default="lake", help="the lake command (e.g. /shared/tmp/vm/vmlake)")
    ap.add_argument("--batch", type=int, default=40, help="packages per Lean run")
    ap.add_argument("--only", nargs="*", help="only these packages (Go paths, or prefixes ending in /...)")
    ap.add_argument("--expand-comment-tabs", action="store_true",
                    help="post-process Lean goose's files as etcd-grove's goose.py does for some projects")
    args, rest = ap.parse_known_args()
    env = lean_env()
    lake = shlex.split(args.lake)

    if not args.no_export:
        run([sys.executable, path.join(ROOT, "etc/update-goose-new.py"), "--export-ast", args.src_root] + rest,
            cwd=ROOT)
    elif rest:
        ap.error(f"unknown arguments {rest} (with --no-export)")
    mods = source_modules(args.src_root, args.module_prefix)
    if args.only:
        def wanted(m):
            p = m[len(args.module_prefix) + 1:]
            return any(go_ident_path(o.rstrip("/.")).replace("/", ".") == p or
                       (o.endswith("/...") and p.startswith(go_ident_path(o[:-4]).replace("/", ".")))
                       for o in args.only)
        mods = [m for m in mods if wanted(m)]
    with open(path.join(ROOT, ".goose-lean-diff.build.log"), "w") as log:
        r = subprocess.run(lake + ["build", "Perennial.Goose.TranslateFile", "Perennial.Goose.File"] + mods,
                           cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    if r.returncode != 0:
        sys.exit("lake build failed: see .goose-lean-diff.build.log")
    pkgs = lean_outputs(mods, lake, env, args.batch, args.module_prefix)

    totals = collections.Counter()
    reasons = collections.Counter()
    rows, diffs = [], []
    for p in sorted(pkgs):
        go_files = code_files(args.code_root, p)
        if not go_files:
            continue  # not a package the Go translator translates
        lean_files = pkgs[p]["files"]
        if args.expand_comment_tabs:
            lean_files = {k: expand_comment_tabs(v, p) for k, v in lean_files.items()}
        for name, text in lean_files.items():
            dump = path.join(ROOT, ".goose-lean-diff", "out", go_ident_path(p) + (("/" + name) if name else "") + ".lean")
            os.makedirs(path.dirname(dump), exist_ok=True)
            with open(dump, "w") as f:
                f.write(text)
        chunked = len(go_files) > 1
        st = collections.Counter()
        if lean_files == go_files:
            st["identical"] = 1
        else:
            gd = decls_of("\n".join(go_files[k] for k in sorted(go_files)))
            ld = decls_of("\n".join(lean_files[k] for k in sorted(lean_files)))
            for k, text in gd.items():
                kind = kind_of(k[0], k[1], text)
                if k in ld and ld[k] == text:
                    st[kind + " same"] += 1
                elif k in ld:
                    st[kind + " differs"] += 1
                    diffs.append((p, k, kind, first_diff(text, ld[k])))
                else:
                    st[kind + " missing"] += 1
            for k in ld:
                if k not in gd:
                    st[kind_of(k[0], k[1], ld[k]) + " extra"] += 1
            if chunked:
                st["chunked"] = 1
        for n, why in pkgs[p]["fail"]:
            reasons[re.sub(r"\d+", "N", why)[:110]] += 1
        totals.update(st)
        rows.append((p, st))

    ident = sum(1 for _, st in rows if st["identical"])
    out = [f"packages: {len(rows)}, identical: {ident}"]
    kinds = sorted({k.rsplit(" ", 1)[0] for k in totals if " " in k})
    for kind in kinds:
        out.append(f"  {kind:10}: same {totals[kind + ' same']}, differs {totals[kind + ' differs']}, "
                   f"missing {totals[kind + ' missing']}, extra {totals[kind + ' extra']}")
    out.append("")
    out.append("Why Lean goose does not translate a declaration:")
    for r, c in reasons.most_common():
        out.append(f"{c:6}  {r}")
    out.append("")
    out.append("Packages:")
    for p, st in rows:
        if st["identical"]:
            out.append(f"  IDENTICAL {p}")
        else:
            out.append(f"            {p}: " + ", ".join(f"{k} {v}" for k, v in sorted(st.items()) if not k.endswith("same")))
    out.append("")
    out.append(f"Differing declarations ({len(diffs)}):")
    for p, k, kind, (line, g, l) in diffs:
        out.append(f"--- {p}: {kind} {k[0]} {k[1]} (line {line})")
        out.append(f"    go:   {g[:300]}")
        out.append(f"    lean: {l[:300]}")
    report = "\n".join(out) + "\n"
    rpath = args.report or path.join(tempfile.gettempdir(), "goose-lean-diff.txt")
    with open(rpath, "w") as f:
        f.write(report)
    print("\n".join(out[: out.index("Packages:")]))
    print(f"full report: {rpath}")


if __name__ == "__main__":
    main()
