#!/usr/bin/env python3
"""Rebuild from sources with a local Lean installation and compiled Mathlib.

Requires Python >= 3.10. This program does not fetch packages, update a
checkout, or write compiled modules into a source directory.
"""
import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "SCBasic", "SCSet", "SCCard", "SCSeed", "SCLower", "SCScale", "SCChoice",
    "SCClique", "SCGain", "SCUpper", "SCStatement", "SCBinary", "SCEnergy",
    "SCMain", "SCAudit",
)
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PUBLIC = re.compile(r"^(?:@\[simp\]\s+)?(?:theorem|lemma|def|abbrev)\s+(\w+)", re.M)


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def run(argv, *, cwd, env):
    proc = subprocess.run(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout, end="")
        raise RuntimeError(f"{Path(argv[0]).name} failed with status {proc.returncode}")
    return proc.stdout


def axiom_check(text, expected):
    reports = {}
    variants = Counter()
    for line in text.splitlines():
        if not line.startswith("'SumCover."):
            continue
        m = re.fullmatch(r"'SumCover\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|"
                         r"does not depend on any axioms)", line)
        require(m, f"Unrecognized axiom report: {line}")
        name, deps = m.groups()
        require(name not in reports, f"Duplicate report for {name}")
        used = set(deps.split(", ")) if deps else set()
        require(used <= AXIOMS, f"Unexpected dependency in {name}: {used-AXIOMS}")
        reports[name] = used
        variants[tuple(sorted(used))] += 1
    require(reports.keys() == expected, f"Axiom coverage differs by {expected ^ reports.keys()}")
    for d in ("uniform_random_sumsets", "possible_failure", "full_failure",
              "cube_half", "arbitrarily_large_cubes"):
        print(f"{d} -> {', '.join(sorted(reports[d]))}", flush=True)
    for deps, count in sorted(variants.items()):
        print(f"{count} declarations with {', '.join(deps) or 'no axioms'}")
    print(f"Checked {len(reports)} public declarations", flush=True)


def check_finite(scratch, env):
    source = ROOT / "checks" / "small_groups.py"
    expected = source.with_suffix(".tsv").read_text(encoding="utf-8-sig").splitlines()
    actual = run([sys.executable, "-B", str(source)], cwd=scratch, env=env).splitlines()
    require(expected == actual, "Finite outputs differ from the published table")
    rows = [line.split("\t") for line in actual[1:]]
    total = sum(2 ** int(x[1]) for x in rows)
    require((len(rows), total) == (25, 398350), "Unexpected finite test coverage")
    print(f"Exact finite checks passed for {len(rows)} groups and {total} targets", flush=True)


def rebuild(args, scratch, env):
    packages = args.packages.resolve()
    binary = args.bin.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean, checker = (binary / (s + suffix) for s in ("lean", "leanchecker"))
    require(lean.is_file() and checker.is_file(), "Supply the actual Lean 4.33.1 bin directory")
    lib = packages / "mathlib"
    require((lib / ".lake/build/lib/lean/Mathlib/Data/Nat/Log.olean").is_file(),
            "Supply a compiled Mathlib under a Lake packages directory")
    env["PATH"] = str(binary) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join([str(scratch)] + [
        str(x / ".lake/build/lib/lean") for x in sorted(packages.iterdir())
        if (x / ".lake/build/lib/lean").is_dir()])
    version = run([str(lean), "--version"], cwd=scratch, env=env).strip()
    require("version 4.33.1," in version, f"Unexpected toolchain: {version}")
    print(version, flush=True)
    if (lib / ".git").exists() and shutil.which("git"):
        commit = run(["git", "--no-optional-locks", "rev-parse", "HEAD"], cwd=lib, env=env).strip()
        require(commit == MATHLIB, f"Unexpected Mathlib revision: {commit}")
        print(f"Mathlib HEAD {commit}", flush=True)
    else:
        print("Mathlib commit not checked locally. Expected " + MATHLIB, flush=True)

    expected = set()
    source_hash = hashlib.sha256()
    for name in MODULES:
        path = ROOT / "lean" / (name + ".lean")
        source = path.read_text(encoding="utf-8")
        expected.update(PUBLIC.findall(source))
        source_hash.update(source.encode("utf-8"))
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source),
                f"Disallowed declaration or proof shortcut in {name}")
        (scratch / path.name).write_text(source, encoding="utf-8", newline="\n")
        result = run([str(lean), "-j3", "--trust=0", "-R", ".", "-o", name + ".olean",
                      path.name], cwd=scratch, env=env)
        require("warning:" not in result and "error:" not in result, result)
        print(f"Built {name}", flush=True)
        if name == "SCAudit":
            axiom_check(result, expected)
            if args.show:
                print(result, flush=True)
    print("SHA-256 of the ordered Lean sources with LF endings", source_hash.hexdigest(), flush=True)
    print("Starting fresh kernel replay of SCMain and its imports", flush=True)
    replay = run([str(checker), "--verbose", "--fresh", "SCMain"], cwd=scratch, env=env)
    print(replay.strip(), flush=True)
    require("replaying SCMain with --fresh" in replay, "Missing replay confirmation")
    print("Fresh kernel replay passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="Lake packages directory containing mathlib and its dependencies")
    parser.add_argument("--bin", type=Path, help="Actual Lean 4.33.1 toolchain bin directory")
    parser.add_argument("--scratch", type=Path, help="Existing parent for a temporary, isolated build")
    parser.add_argument("--finite-only", action="store_true", help="Run only the independent small-group checks")
    parser.add_argument("--show", action="store_true", help="Also print all axiom reports and final Lean statements")
    args = parser.parse_args()
    if not args.finite_only and not (args.packages and args.bin):
        parser.error("specify --packages and --bin, or use --finite-only")
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    with tempfile.TemporaryDirectory(prefix="sumsets-", dir=args.scratch) as tmp:
        scratch = Path(tmp).resolve()
        if not args.finite_only:
            rebuild(args, scratch, env)
        check_finite(scratch, env)


if __name__ == "__main__":
    main()
