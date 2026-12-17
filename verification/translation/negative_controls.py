#!/usr/bin/env python3
"""Try the unchanged proof against temporary variants of the question."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CASES = (
    ("noise variance changed", "P.map N = gaussianReal 0 1", "P.map N = gaussianReal 0 2"),
    ("observation changed", "Real.sqrt s * X u + N u", "Real.sqrt s * X u + 2 * N u"),
    ("finite-alphabet hypothesis inserted", "IndepFun Y W Q →",
     "IndepFun Y W Q → (∃ A : Set ℝ, A.Finite ∧ (P.map X) Aᶜ = 0) →"),
    ("reflection alternative replaced by rescaling", "Q.map (fun ξ => -Y ξ)",
     "Q.map (fun ξ => 2 * Y ξ)"),
)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", type=Path)
    root = ap.parse_args().repository.resolve()
    source = (HERE/"PublishedQuestion.lean").read_text()
    proof = HERE / "PublishedVerdict.lean"
    for label, original, replacement in CASES:
        if source.count(original) != 1:
            raise RuntimeError("Source has changed")
        with tempfile.TemporaryDirectory(prefix="mmse-control-") as tmp:
            d = Path(tmp)
            env = dict(os.environ, LEAN_PATH=tmp)
            alt = d/"PublishedQuestion.lean"
            alt.write_text(source.replace(original, replacement))
            cmd = ["lake", "env", "lean", "-DwarningAsError=true"]
            subprocess.run(cmd + ["--root="+tmp, "-o", str(alt.with_suffix(".olean")), str(alt)],
                           cwd=root, env=env, check=True)
            p = subprocess.run(cmd + ["--root="+str(HERE), str(proof)], cwd=root, env=env,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            err = re.search(r"PublishedVerdict\.lean:(\d+):\d+: error: ([^\n]+)", p.stdout)
            if (p.returncode == 0 or not err or int(err[1]) < 13 or
                    not re.search(r"mismatch|unsolved goals|Invalid field|invalid field|does not have|function expected",
                                  p.stdout, re.I)):
                raise RuntimeError(label + "\n" + p.stdout[:700])
            print(label + " — proof rejected at line " + err[1] + " (" + err[2].strip() + ")",
                  flush=True)
    print("Four temporary questions compiled. The unchanged Lean proof failed on each.")


if __name__ == "__main__":
    main()
