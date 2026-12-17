#!/usr/bin/env python3
"""Build and replay the 465 library modules and the 18 additional proof modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parent
ROOT = VERIFY.parent
sys.path.insert(0, str(VERIFY))
import statements

TRANSLATION = ("PublishedQuestion", "PublishedVerdict", "SourceClaim", "DecisionTest", "CenteredCheck")
ADDITIONAL = ("PacketBounds", "LocalContour", "GroupTails", "ResidueWindow",
              "DensityMinimum", "DensityVerdict", "ExactResidue")
EXTRA = (*statements.FILES, *TRANSLATION, *ADDITIONAL)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def files():
    result = sorted((ROOT / "lean").glob("*.lean"))
    require(len(result) == 465, "Unexpected library module count")
    for d, group in ((VERIFY, statements.FILES), (VERIFY / "translation", TRANSLATION),
                     (HERE, ADDITIONAL)):
        result.extend(d / (name + ".lean") for name in group)
    require(len(set(p.stem for p in result)) == 483, "Duplicate module")
    return result


def digest():
    h = hashlib.sha256()
    for p in sorted(files()):
        require(not p.is_symlink(), "Unexpected link")
        h.update(p.relative_to(ROOT).as_posix().encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def invoke(env, *args, log=None):
    command = ["lake", "env", *map(str, args)]
    if log is None:
        return subprocess.run(command, env=env, cwd=ROOT, check=True)
    with log.open("wb") as f:
        subprocess.run(command, env=env, cwd=ROOT, stdout=f, stderr=subprocess.STDOUT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="New directory for the combined build")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=str(out))
    start = digest()
    require((ROOT / ".lake/build/lib/lean/RConjecture.olean").is_file(), "Build the library first")
    print("Lean source SHA-256", start, flush=True)
    for src in files()[465:]:
        print("Checking", src.relative_to(ROOT).as_posix(), flush=True)
        log = out / (src.stem + ".txt")
        invoke(env, "lean", "-DwarningAsError=true", "--root=" + str(src.parent),
               "-o", out / (src.stem + ".olean"), src, log=log)
        reported = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", log.read_text(), re.M)
        targets = re.findall(r"^#print axioms (\S+)$", src.read_text(), re.M)
        require(len(reported) == len(targets), "Incomplete axiom report")
        for (name, ax), t in zip(reported, targets):
            require((t == name or name.endswith("." + t)) and set(ax.split(", ")) == AXIOMS,
                    "Unexpected theorem or axiom set for " + t)
        if src.stem in ADDITIONAL:
            require(targets, "Missing theorem list")
            print(log.read_text(), end="", flush=True)
    root = out / "FullProof.lean"
    root.write_text("".join(f"import {m}\n" for m in ("RConjecture", *EXTRA)))
    invoke(env, "lean", "-DwarningAsError=true", "--root=" + str(out), "-o", root.with_suffix(".olean"), root)
    print("Replaying all 483 modules in a fresh kernel.", flush=True)
    invoke(env, "leanchecker", "-v", "--fresh", "FullProof")
    require(start == digest(), "Lean sources changed while checking")
    (out / "source.sha256").write_text(start + "\n")
    print("Fresh kernel replay passed for the library and all 18 additional proof modules.")


if __name__ == "__main__":
    main()
