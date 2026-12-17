#!/usr/bin/env python3
"""Recheck the translation against a built checkout of the MMSE paper."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIGEST = "52548b0f0045e1c6805a77d135ecf7ad58bb9210de2cf2df0711e0fde53a5bd0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["PublishedQuestion", "PublishedVerdict", "SourceClaim",
           "DecisionTest", "CenteredCheck"]
PROOFS = {"published_conjecture_false", "least_error", "optimum_eq",
          "any_realization", "fixed_pair", "separate_channels",
          "centered_symmetry", "finite_reference", "verdict"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def library_check(repo):
    src = sorted((repo / "lean").glob("*.lean"))
    require(len(src) == 465, "Expected a checkout containing 465 library modules")
    sha = hashlib.sha256()
    for f in sorted(src + [repo / p for p in
                           ("Audit.lean", "lean-toolchain", "lakefile.toml",
                            "lake-manifest.json", "verify.py")]):
        sha.update(f.relative_to(repo).as_posix().encode() + b"\x00"
                   + hashlib.sha256(f.read_bytes()).digest())
    require(sha.hexdigest() == DIGEST, "The library or verification inputs have changed")
    print("Library inputs", sha.hexdigest(), flush=True)
    for name in ("PublishedQuestion", "SourceClaim"):
        deps = re.findall(r"^import (\S+)$", (HERE / (name+".lean")).read_text(), re.M)
        require(deps and all(x.startswith("Mathlib.") for x in deps),
                "Unexpected import in " + name)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", type=Path, help="Path to built MMSE repository")
    ap.add_argument("--fresh", action="store_true",
                    help="Replay the direct proof with its imports in a fresh kernel")
    ap.add_argument("--lean4lean", type=Path, help="Path to prepared project_replay driver")
    args = ap.parse_args()
    repo = args.repository.resolve()
    library_check(repo)
    with tempfile.TemporaryDirectory(prefix="mmse-translation-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = tmp

        def run(*command):
            p = subprocess.run(["lake", "env", *map(str, command)], cwd=repo, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(p.stdout, end="", flush=True)
            require(p.returncode == 0, "Check failed for " + str(command[0]))
            return p.stdout

        for m in MODULES + ["TranslationAudit", "DependencyCheck"]:
            print("Checking", m, flush=True)
            out = run("lean", "-DwarningAsError=true", "--root="+str(HERE), "-o",
                      Path(tmp)/(m+".olean"), HERE/(m+".lean"))
            if m == "TranslationAudit":
                reports = re.findall(r"^'TranslationCheck\.(\w+)' depends on axioms: \[([^\]]*)\]$",
                                     out, re.M)
                require(len(reports) == len(PROOFS) and {k for k, v in reports} == PROOFS,
                        "Missing axiom reports")
                for n, ax in reports:
                    require(set(ax.split(", ")) == AXIOMS, "Unexpected axioms for " + n)
            if m == "DependencyCheck":
                require("Direct library declarations used by the conditional-expectation verdict "
                        "[MMSE.countable_counterexample]" in out, "Missing proof dependency check")
                require("from 0 MMSE modules" in out, "Question dependency check incomplete")
        res = run("leanchecker", "-v", *MODULES)
        require(set(re.findall(r"^replaying (\w+)$", res, re.M)) == set(MODULES),
                "Missing kernel replay")
        if args.fresh:
            res = run("leanchecker", "-v", "--fresh", "PublishedVerdict")
            require("replaying PublishedVerdict with --fresh" in res,
                    "Missing fresh replay")
        if args.lean4lean:
            res = run(args.lean4lean.resolve(), "TranslationAudit", *MODULES)
            require("Lean4Lean replayed 16 project declarations" in res,
                    "Unexpected project declaration inventory")
            require("Skipping compiler-generated" not in res, "Unexpected skipped declaration")
        print("All requested checks passed.")


if __name__ == "__main__":
    main()
