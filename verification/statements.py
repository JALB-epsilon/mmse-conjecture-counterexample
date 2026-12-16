#!/usr/bin/env python3
"""Check the six supplemental Lean files after building the MMSE library."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FILES = ("Restatement", "Direct", "AllDecoders", "TheoremOne",
         "GaussianExtremality", "ResidueCheck")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source_digest():
    h = sha256()
    directory = ROOT / "verification"
    for name in sorted(["statements.py"] + [f + ".lean" for f in FILES]):
        path = directory / name
        if path.is_symlink() or not path.is_file():
            sys.exit(f"Missing or linked supplemental source {name}")
        h.update(name.encode() + b"\0" + sha256(path.read_bytes()).digest())
    return h.hexdigest()


def check_file(name, env, out):
    path = Path("verification") / (name + ".lean")
    print("Checking", path.as_posix(), flush=True)
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--root=verification",
           "-o", str(out / (name + ".olean")), str(path)]
    proc = subprocess.run(cmd, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)
    requested = re.findall(r"^#print axioms (\S+)$", (ROOT / path).read_text(), re.M)
    reported = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", proc.stdout, re.M)
    if not requested or len(reported) != len(requested):
        sys.exit(f"Incomplete axiom report for {path}")
    for target, (theorem, axioms) in zip(requested, reported):
        if theorem != target and not theorem.endswith("." + target):
            sys.exit(f"Unexpected theorem {theorem}")
        if set(axioms.split(", ")) != AXIOMS:
            sys.exit(f"Unexpected axioms for {theorem}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="also replay the library and all six tests in a fresh kernel")
    args = parser.parse_args()
    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    digest = source_digest()
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        env["LEAN_PATH"] = str(out)
        for name in FILES:
            check_file(name, env, out)
        if args.replay:
            entry = out / "MMSEStatementChecks.lean"
            entry.write_text("".join(f"import {m}\n" for m in ("RConjecture", *FILES)))
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--root=" + tmp,
                            "-o", str(entry.with_suffix(".olean")), str(entry)],
                           cwd=ROOT, env=env, check=True)
            subprocess.run(["lake", "env", "leanchecker", "-v", "--fresh", entry.stem],
                           cwd=ROOT, env=env, check=True)
            print("Fresh kernel replay passed for the library and all six supplemental files.")
    if source_digest() != digest:
        sys.exit("Supplemental sources changed during verification.")
    print("Supplemental source SHA-256", digest)
    print("All six supplemental checks passed.")


if __name__ == "__main__":
    main()
