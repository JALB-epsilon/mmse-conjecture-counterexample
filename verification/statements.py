#!/usr/bin/env python3
"""Typecheck four statement-level tests after building the MMSE library."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FILES = ("Restatement", "Direct", "AllDecoders", "TheoremOne")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    for name in FILES:
        path = Path("verification") / (name + ".lean")
        print("Checking", path, flush=True)
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                              cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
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
    print("All four statement checks passed.")


if __name__ == "__main__":
    main()
