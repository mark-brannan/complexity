#!/usr/bin/env python3
"""Check every Lean package in this repository, on this machine.

Usage: scripts/check.py [--lake-check] [package ...]
       (default: all packages; the root one is `complexity`)

For each package, in order:
  build    lake build; fails on an `example` resting on `sorry`, which declares
           nothing for the next step to see
  axioms   every declaration rests on Lean's three standard axioms only; one that
           rests on `sorry` must be listed in known-sorries.txt. Every .lean file
           of the library, or beside its root module, must be imported by it,
           or it would go unchecked
  listed   comparator.json, where Refuto reads its targets, names every theorem
  kernel   `leanchecker` replays the package's own modules through Lean's kernel
  refuto   mechanical search for contradictory hypotheses and, for an open
           statement, a counterexample; calls no model. Refuto's sandbox sees
           the package read-only, so with an open statement over Mathlib, Lake
           first checks all of Mathlib here, where it can write its .hash files

--lake-check adds `lake check` to the kernel step: a sandboxed rebuild that also
replays everything imported. With Mathlib that takes minutes, so it is off by
default. It refuses any `sorry`, so a package with known ones skips it, and says so.

Exit: 0 passed, known sorries counted in the last line; 1 a check failed.
Needs elan, uv, bubblewrap and git. The first run downloads Mathlib (about 8 GB
on disk). Refuto's run records stay in ~/.cache/complexity-checks.
"""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGES = {"complexity": (ROOT, "Complexity"),
            "walkthrough": (ROOT / "walkthrough", "Walkthrough")}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REFUTO = ["uvx", "--python", "3.14", "refuto@0.1.0"]
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "complexity-checks"


class Failed(Exception):
    pass


def run(cmd, cwd, env=None):
    done = subprocess.run([str(c) for c in cmd], cwd=cwd, env={**os.environ, **(env or {})},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return done.returncode, done.stdout


def must(cmd, cwd, env=None):
    code, out = run(cmd, cwd, env)
    if code:
        raise Failed(f"{' '.join(map(str, cmd))} exited {code}\n{out.strip()}")
    return out


def known_sorries(package):
    lines = (ROOT / "known-sorries.txt").read_text().splitlines()
    pairs = [line.split() for line in lines if line.strip() and not line.startswith("#")]
    return {name for pkg, name in pairs if pkg == package}


def uses_mathlib(where):
    return '"mathlib"' in (where / "lakefile.toml").read_text()


def build(where):
    mathlib = where / ".lake/packages/mathlib"
    if uses_mathlib(where) and not (mathlib / ".lake/build/lib/lean/Mathlib.olean").exists():
        must(["lake", "exe", "cache", "get"], where)
    out = must(["lake", "build"], where)
    warned = r"^warning: (.+?):(\d+):(\d+): declaration uses .sorry."
    for path, line, col in re.findall(warned, out, re.M):
        source = (where / path).read_text().splitlines()[int(line) - 1]
        if source[int(col):].startswith("example"):
            raise Failed(f"{path}:{line} is an `example` resting on sorry")
    return "ok"


def audit(where, lib):
    out = must(["lake", "env", "lean", "--run", ROOT / "scripts/Audit.lean", lib], where)
    rows = [line.split("\t") for line in out.splitlines()]
    modules = [r[1] for r in rows if r[0] == "module"]
    theorems = {r[1] for r in rows if r[0] == "theorem"}
    axioms = {(r[1], r[2]) for r in rows if r[0] == "axiom"}
    if not modules:
        raise Failed(f"found no modules in {lib}")
    files = {".".join(f.relative_to(where).with_suffix("").parts)
             for f in [*where.glob("*.lean"), *(where / lib).rglob("*.lean")]}
    if unimported := sorted(files - set(modules)):
        raise Failed(f"outside {lib}, so not checked; move it under {lib}/ and import it: "
                     f"{', '.join(unimported)}")
    return modules, theorems, axioms


def check_axioms(axioms, known):
    bad = sorted((n, a) for n, a in axioms if a not in STANDARD | {"sorryAx"})
    sorries = {n for n, a in axioms if a == "sorryAx"}
    bad += [(n, "sorry, not in known-sorries.txt") for n in sorted(sorries - known)]
    if bad:
        raise Failed("\n".join(f"{n} rests on {a}" for n, a in bad))
    solved = sorted(known - sorries)
    note = f"; no longer open, delete from known-sorries.txt: {', '.join(solved)}" if solved else ""
    return sorries, (f"ok, but known sorries: {', '.join(sorted(sorries))}"
                     if sorries else "ok, no sorry") + note


def check_listed(where, theorems):
    named = set(json.loads((where / "comparator.json").read_text())["theorem_names"])
    if named != theorems:
        raise Failed(f"comparator.json is missing {sorted(theorems - named)} "
                     f"and names unknown {sorted(named - theorems)}")
    return f"ok, {len(named)} theorems"


def check_kernel(where, modules, sorries, lake_check):
    must(["lake", "env", "leanchecker", *modules], where)
    if not lake_check:
        return "ok by leanchecker"
    if sorries:
        return "ok by leanchecker; `lake check` skipped, it refuses any sorry"
    must(["lake", "check"], where)
    return "ok by leanchecker and `lake check`"


def check_refuto(package, where, sorries):
    if sorries and uses_mathlib(where):
        # For an open statement over Mathlib, Refuto asks Lake this same question in its sandbox.
        # Lake answers by reading a .hash file beside each build file and writes any that is
        # missing, which the sandbox's read-only mount refuses: Refuto then stops with no verdict.
        # Asked here first, Lake writes them. Its answer is Refuto's to judge, so it is not read.
        run(["lake", "build", "--no-build", "+Mathlib:olean"], where)
    record = CACHE / "runs" / f"{package}-{time.strftime('%Y%m%dT%H%M%S')}-{os.getpid()}"
    env = {"REFUTO_STAGE0_RUNTIME": "bwrap", "REFUTO_STAGE0_WORK": str(CACHE / "refuto")}
    (CACHE / "runs").mkdir(parents=True, exist_ok=True)
    out = must([*REFUTO, "test", where, "--run-dir", record, "--jobs", "4", "-t", "60s"], ROOT, env)
    summary = out[out.rindex("\nexit "):].strip().splitlines()[1:]
    return "nothing refuted\n" + "\n".join(line for line in summary if line.strip())


def check(package, lake_check):
    where, lib = PACKAGES[package]
    state = {}

    def axioms():
        state["modules"], state["theorems"], found = audit(where, lib)
        state["sorries"], text = check_axioms(found, known_sorries(package))
        return text

    steps = [("build", lambda: build(where)),
             ("axioms", axioms),
             ("listed", lambda: check_listed(where, state["theorems"])),
             ("kernel", lambda: check_kernel(where, state["modules"], state["sorries"],
                                            lake_check)),
             ("refuto", lambda: check_refuto(package, where, state["sorries"]))]
    print(package, flush=True)
    for name, step in steps:
        start = time.monotonic()
        try:
            text, failed = step(), False
        except (Failed, OSError, ValueError) as err:
            text, failed = f"FAILED\n{err}", True
        first, *rest = text.splitlines()
        print(f"  {name:<8}{time.monotonic() - start:4.0f} s  {first}")
        print("".join(f"                  {line}\n" for line in rest), end="", flush=True)
        if failed:
            return None
    return state["sorries"]


def main():
    args = sys.argv[1:]
    lake_check = "--lake-check" in args
    names = [a for a in args if a != "--lake-check"] or list(PACKAGES)
    if unknown := set(names) - set(PACKAGES):
        sys.exit(f"unknown package {sorted(unknown)}; one of {sorted(PACKAGES)}\n\n{__doc__}")
    results = {name: check(name, lake_check) for name in names}
    failed = [name for name, sorries in results.items() if sorries is None]
    if failed:
        sys.exit(f"FAILED: {', '.join(failed)}")
    count = sum(len(s) for s in results.values())
    print(f"PASSED, known sorries: {count}" if count else "PASSED, no sorry")


if __name__ == "__main__":
    main()
