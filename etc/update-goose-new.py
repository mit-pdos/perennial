#!/usr/bin/env python3

import atexit
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from os import path


@dataclass
class Proj:
    name: str
    repo: str
    pkgs: list[str]


def create_proj(name=None, repo=None, pkgs=None):
    if name is None:
        name = repo.split("/")[-1]
    if pkgs is None:
        pkgs = ["./..."]
    return Proj(name, repo, pkgs)


# The Go toolchain Perennial's translations are generated with: the standard
# library goose translates is this toolchain's GOROOT, so another version gives
# other output (and go1.26.0's go list does not find internal/gomodel, a
# standard-library package only an overlay adds).
GO_VERSION = "go1.26.11"


def check_go_version():
    try:
        out = subprocess.run(["go", "env", "GOVERSION"], capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"update-goose-new: cannot run go: {e}")
    if out != GO_VERSION:
        sys.exit(
            f"update-goose-new: the go on PATH is {out}; Perennial's translations are generated "
            f"with {GO_VERSION} (put it first on PATH, with GOTOOLCHAIN=local), or pass --any-go"
        )


# define the supported projects
projs = [
    create_proj(repo="goose-lang/std"),
    create_proj(repo="tchajed/marshal"),
    create_proj(repo="goose-lang/primitive", pkgs=["."]),
    create_proj(repo="mit-pdos/go-liveness"),
]


class ProcessManager:
    def __init__(self, dry_run=None, verbose=None, max_procs=1):
        self._processes = []
        self._dry_run = dry_run
        self._verbose = verbose
        self._max_procs = max_procs
        # the last non-zero exit code
        self._failed_status = None

    def run_command(self, args):
        if self._dry_run or self._verbose:
            print(" ".join(args))
        if not self._dry_run:
            self._processes.append(subprocess.Popen(args, stderr=subprocess.PIPE))
        else:
            return None

    def _wait1(self):
        if self._processes:
            p = self._processes.pop()
            stdout_bytes, stderr_bytes = p.communicate()
            sys.stderr.buffer.write(stderr_bytes)
            if p.returncode != 0 and (self._failed_status is not None):
                self._failed_status = p.returncode
                # finish everything running and then exit
                self.wait_all()
                sys.exit(self._failed_status)

    def wait_all(self):
        while self._processes:
            self._wait1()

    # wait if there are too many pending processes
    def check(self):
        while len(self._processes) > self._max_procs:
            self._wait1()


def main():
    import argparse

    parser = argparse.ArgumentParser(description="Update goose output")
    parser.add_argument(
        "--compile", help="also compile and install goose", action="store_true"
    )
    parser.add_argument(
        "-n",
        "--dry-run",
        help="print commands without running them",
        action="store_true",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        help="print commands in addition to running them",
        action="store_true",
    )
    parser.add_argument(
        "-a",
        "--all",
        help="translate all code, assuming it is found in `<ALL>/<proj_name>`",
        metavar="ALL_PATH",
        nargs="?",
        const="..",
    )
    parser.add_argument(
        "--modelcheck",
        help="instead of translating, run goose's modelcheck over the same packages "
        "and configurations (docs/design/unsafe-memory.md, R4); exit 1 on a finding",
        action="store_true",
    )
    parser.add_argument(
        "--no-skiplint",
        help="do not run goose's skiplint (a best-effort lint of the goose configs' skip "
        "entries, run after translating; its warnings never fail the update)",
        action="store_true",
    )
    parser.add_argument(
        "--any-go",
        help=f"run with whatever go is on PATH, not only {GO_VERSION} (the output then differs "
        "wherever the standard library does)",
        action="store_true",
    )
    parser.add_argument(
        "--goose-examples",
        help="also translate tests in Goose",
        action="store_true",
    )
    parser.add_argument(
        "--models",
        help="translate Go models (e.g., channels and strings)",
        action="store_true",
    )
    parser.add_argument(
        "--proph",
        help="translate proph, Perennial's package of prophecy variables (its own module, in proph/)",
        action="store_true",
    )
    parser.add_argument(
        "--export-ast",
        metavar="DIR",
        default=None,
        help="instead of translating, only export each package's typed syntax with goose-ast "
        "(Lean goose's input) to DIR, a Lean source root (etc/goose-lean-diff.py)",
    )
    parser.add_argument(
        "--translator",
        choices=["go", "lean", "both"],
        default="go",
        help="which translator writes Perennial/Code: goose (go, the default), Lean goose (lean: "
        "goose-lean on each package's goose-ast export; proofgen runs as before), or goose with "
        "Lean goose checking that its files are the same (both: exit 1 on a difference)",
    )
    parser.add_argument(
        "--goose-lean",
        metavar="PATH",
        default=None,
        help="the goose-lean executable (default: .lake/build/bin/goose-lean, built with "
        "`lake build goose-lean` if missing)",
    )
    parser.add_argument(
        "--no-lean-equiv",
        action="store_true",
        help="do not regenerate Perennial/Goose/Equiv (the proofs that Lean goose's "
        "translations equal the Go translator's: etc/goose-lean-equiv.py)",
    )
    parser.add_argument(
        "--std-lib",
        help="translate (parts of) Go standard library",
        action="store_true",
    )
    parser.add_argument(
        "--gokv",
        help="translate gokv's grove_ffi, vendored in goose/testdata/gokv",
        action="store_true",
    )
    for proj in projs:
        parser.add_argument(
            f"--{proj.name}",
            help=f"path to {proj.repo} repo (skip translation if not provided)",
            metavar=f"{proj.name.upper()}_PATH",
            default=None,
        )

    args = parser.parse_args()
    # (--modelcheck writes nothing, and etc/land.sh runs it with the go it finds)
    if not args.any_go and not args.dry_run and not args.modelcheck and not args.export_ast:
        check_go_version()

    if args.all:
        setattr(args, "std_lib", True)
        setattr(args, "models", True)
        setattr(args, "proph", True)
        setattr(args, "goose_examples", True)
        setattr(args, "gokv", True)
        for proj in projs:
            proj_path = path.join(args.all, proj.name)
            proj_arg = proj.name.replace("-", "_")
            if getattr(args, proj_arg, None) is None and os.path.isdir(proj_path):
                setattr(args, proj_arg, proj_path)

    # this script lives in etc/
    perennial_dir = path.join(path.dirname(os.path.realpath(__file__)), "..")
    code_dir = path.join(perennial_dir, "Perennial/Code")
    proof_dir = path.join(perennial_dir, "Perennial/GeneratedProof")
    goose_dir = path.join(perennial_dir, "goose")

    def proj_dir(name):
        return getattr(args, name.replace("-", "_"))

    for proj in projs:
        if proj_dir(proj.name) is not None and not os.path.isdir(proj_dir(proj.name)):
            parser.error(f"{proj.name} directory does not exist")

    if not os.path.isdir(goose_dir):
        parser.error("goose directory does not exist")

    max_procs = os.cpu_count()
    # don't want too many processes since each goose invocation also has some
    # parallelism
    if max_procs and max_procs > 1:
        max_procs = max_procs / 2
    pm = ProcessManager(
        dry_run=args.dry_run,
        verbose=args.verbose,
        max_procs=max_procs,
    )

    def do_run(cmd_args):
        pm.run_command(cmd_args)

    def compile_goose():
        old_dir = os.getcwd()
        os.chdir(perennial_dir)
        do_run(["go", "install", "./goose/cmd/goose", "./goose/cmd/proofgen"])
        os.chdir(old_dir)
        pm.wait_all()

    modelcheck_failures = []
    if args.modelcheck:
        modelcheck_dir = tempfile.mkdtemp(prefix="modelcheck-")
        atexit.register(shutil.rmtree, modelcheck_dir, ignore_errors=True)
        modelcheck_bin = path.join(modelcheck_dir, "modelcheck")
        subprocess.run(
            ["go", "build", "-o", modelcheck_bin, "./goose/cmd/modelcheck"],
            cwd=perennial_dir,
            check=True,
        )

    # goose-ast exports each translated package to Perennial/GoSource (Lean goose's
    # input), alongside the Go translator's output
    export_dir = args.export_ast or path.join(perennial_dir, "Perennial/GoSource")
    goose_ast_bin = None
    if not args.modelcheck and not args.dry_run:
        goose_ast_dir = tempfile.mkdtemp(prefix="goose-ast-")
        atexit.register(shutil.rmtree, goose_ast_dir, ignore_errors=True)
        goose_ast_bin = path.join(goose_ast_dir, "goose-ast")
        subprocess.run(
            ["go", "build", "-o", goose_ast_bin, "./cmd/goose-ast"],
            cwd=goose_dir,
            check=True,
        )

    # --translator lean/both: each package is also exported to lean_export_dir, which Lean goose
    # (goose-lean) translates once every export is written
    lean_export_dir = None
    goose_lean_bin = None
    if args.translator != "go" and not args.modelcheck and not args.dry_run and not args.export_ast:
        lean_export_dir = tempfile.mkdtemp(prefix="goose-lean-src-")
        atexit.register(shutil.rmtree, lean_export_dir, ignore_errors=True)
        goose_lean_bin = args.goose_lean or path.join(perennial_dir, ".lake/build/bin/goose-lean")
        if not path.exists(goose_lean_bin):
            subprocess.run(["lake", "build", "goose-lean"], cwd=perennial_dir, check=True)

    # skiplint (goose/cmd/skiplint): separate from the translator, which neither
    # runs it nor depends on it; its warnings are printed at the end
    skiplint_warnings = []
    skiplint_bin = None
    if not args.modelcheck and not args.export_ast and not args.no_skiplint and not args.dry_run:
        skiplint_dir = tempfile.mkdtemp(prefix="skiplint-")
        atexit.register(shutil.rmtree, skiplint_dir, ignore_errors=True)
        skiplint_bin = path.join(skiplint_dir, "skiplint")
        subprocess.run(
            ["go", "build", "-o", skiplint_bin, "./goose/cmd/skiplint"],
            cwd=perennial_dir,
            check=True,
        )

    def run_skiplint(src_path, pkgs, tag_args):
        if skiplint_bin is None:
            return
        cmd = [skiplint_bin, "-configdir", code_dir, "-dir", src_path] + tag_args + pkgs
        if args.verbose:
            print(" ".join(cmd))
        r = subprocess.run(cmd, capture_output=True, text=True)
        skiplint_warnings.extend(r.stdout.splitlines())
        if r.returncode != 0:
            skiplint_warnings.append(
                f"skiplint did not run on {src_path}: {' '.join(pkgs)}: {r.stderr.strip()}"
            )

    def run_goose(src_path, *pkgs, tags=None):
        if src_path is None:
            return
        if not pkgs:
            pkgs = ["."]
        else:
            pkgs = list(pkgs)
        # goose, proofgen, modelcheck and skiplint must load a package with the same tags
        tag_args = ["-tags", ",".join(tags)] if tags else []

        if args.modelcheck:
            cmd = [modelcheck_bin, "-configdir", code_dir, "-dir", src_path] + tag_args + pkgs
            if args.dry_run or args.verbose:
                print(" ".join(cmd))
            if not args.dry_run and subprocess.run(cmd).returncode != 0:
                modelcheck_failures.append(f"{src_path}: {' '.join(pkgs)}")
            return

        if goose_ast_bin is not None:
            do_run([goose_ast_bin, "-out", export_dir, "-configdir", code_dir,
                    "-dir", src_path] + tag_args + pkgs)
        if lean_export_dir is not None:
            do_run([goose_ast_bin, "-out", lean_export_dir, "-configdir", code_dir,
                    "-dir", src_path] + tag_args + pkgs)
        if args.export_ast:
            return

        gopath = os.getenv("GOPATH", default=None)
        if gopath is None or gopath == "":
            gopath = path.join(path.expanduser("~"), "go")

        goose_bin = path.join(gopath, "bin", "goose")
        if args.translator != "lean":
          do_run(
            [
                goose_bin,
                "-out",
                code_dir,
                "-configdir",
                code_dir,
                "-dir",
                src_path,
            ]
            + tag_args
            + pkgs
          )
        run_skiplint(src_path, pkgs, tag_args)

        proofgen_bin = path.join(gopath, "bin", "proofgen")

        do_run(
            [
                proofgen_bin,
                "-out",
                proof_dir,
                "-configdir",
                code_dir,
                "-dir",
                src_path,
            ]
            + tag_args
            + pkgs
        )

    if args.compile:
        compile_goose()

    if args.goose_examples:
        run_goose(
            path.join(goose_dir, "testdata/examples"),
            "./cryptorand",
            "./filteredimport",
            "./skipvars",
            "./semantics",
            "./unittest/...",
            "./channel/...",
            "./crashfs/...",
            "./netfs/...",
            "./grovefile/...",
            "./unsafememory/...",
            "./xpkgalias/...",
            "./modeloverlay",
            "./modelwhole",
        )

    # goose/testdata/gokv is loaded through the examples module, which replaces
    # github.com/mit-pdos/gokv by it
    if args.gokv:
        run_goose(path.join(goose_dir, "testdata/examples"), "github.com/mit-pdos/gokv/grove_ffi")

    if args.models:
        run_goose(goose_dir, "./model/channel")
        run_goose(goose_dir, "./model/strings")

    if args.proph:
        run_goose(path.join(perennial_dir, "proph"))

    # The standard library is translated with the build tag purego, which selects the
    # pure-Go implementations of the crypto packages (crypto/sha1's blockGeneric, where
    # the default build has assembly); it changes no other package. Build tags are
    # those of a whole build: results are about programs built with -tags purego.
    std_tags = ["purego"]
    if args.std_lib:
        run_goose(
            goose_dir,
            "testing",
            "bytes",
            "context",
            "cmp",
            "unsafe",
            "crypto/ed25519",
            "crypto/fips140",
            "crypto/internal/boring",
            "crypto/internal/boring/sig",
            "crypto/internal/fips140",
            "crypto/internal/fips140/drbg",
            "crypto/internal/fips140deps/godebug",
            "crypto/internal/fips140only",
            "crypto/internal/rand",
            "crypto/internal/sysrand",
            "crypto/rand",
            "crypto/sha1",
            "hash",
            "errors",
            "io",
            "io/fs",
            "internal/oserror",
            "internal/poll",
            "internal/syscall/unix",
            "iter",
            "maps",
            "math",
            "math/big",
            "math/rand",
            "math/bits",
            "os",
            "runtime",
            "sort",
            "slices",
            "reflect",
            "internal/abi",
            "internal/reflectlite",
            "strconv",
            "internal/strconv",
            "internal/stringslite",
            "internal/bytealg",
            "internal/byteorder",
            "strings",
            "unicode",
            "unicode/utf8",
            "sync",
            "sync/atomic",
            "syscall",
            "internal/synctest",
            "internal/testlog",
            "internal/race",
            "internal/sync",
            "time",
            "fmt",
            "log",
            "encoding/binary",
            # added by their Go model overlays (Perennial/Code/internal/gomodel.toml,
            # Perennial/Code/internal/reflectcore.toml)
            "internal/gomodel",
            "internal/reflectcore",
            tags=std_tags,
        )

    for proj in projs:
        run_goose(
            proj_dir(proj.name),
            *proj.pkgs,
        )
    # packages whose types (only) are translated, so that the types of the
    # packages above that refer to them can be translated
    if args.std_lib:
        run_goose(goose_dir, "internal/runtime/atomic", "internal/runtime/sys", tags=std_tags)
    pm.wait_all()
    # Lean goose: write (lean) or check (both) the Code files of every package exported
    if lean_export_dir is not None:
        exports = sorted(path.join(d, f) for d, _, fs in os.walk(lean_export_dir) for f in fs
                         if f.endswith(".lean"))
        cmd = [goose_lean_bin, "-out", code_dir] + (["-check"] if args.translator == "both" else []) + exports
        if args.verbose:
            print(" ".join(cmd[:4]) + f" ... ({len(exports)} exports)")
        if subprocess.run(cmd).returncode != 0:
            sys.exit("update-goose-new: Lean goose " +
                     ("differs from goose (above)" if args.translator == "both" else "failed (above)"))
    # the proofs that Lean goose's translations equal the Go translator's, once
    # every package is translated and exported
    if not args.export_ast and not args.modelcheck and not args.dry_run and not args.no_lean_equiv:
        subprocess.run([path.join(perennial_dir, "etc/goose-lean-equiv.py")], check=True)
    if skiplint_warnings:
        print("skiplint (best-effort; every skip reason is still reviewed):", file=sys.stderr)
        for w in skiplint_warnings:
            print("  " + w, file=sys.stderr)
    if modelcheck_failures:
        print("modelcheck reported code the semantics models incorrectly in:", file=sys.stderr)
        for f in modelcheck_failures:
            print("  " + f, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
