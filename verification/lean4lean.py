#!/usr/bin/env python3
"""Replay all modules of the built library with the prepared Lean4Lean driver."""

from pathlib import Path
import os
import sys
import subprocess

if len(sys.argv) != 2:
    sys.exit("Usage: python3 verification/lean4lean.py PATH_TO_PROJECT_REPLAY")
driver = Path(sys.argv[1]).expanduser().resolve(strict=True)
root = Path(__file__).resolve().parent.parent
os.chdir(root)
os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ.get("PATH", "")
modules = [".".join(p.relative_to("lean").with_suffix("").parts) for p in sorted(Path("lean").rglob("*.lean")) if p.stem != "NConjecture"]
subprocess.run(["lake", "env", str(driver), "NConjecture", *modules], check=True)
print("All", len(modules)+1, "modules replayed with Lean4Lean.", flush=True)
