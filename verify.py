#!/usr/bin/env python3
"""Build the Lean sources, audit their signatures and axioms, and replay the kernel."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if not shutil.which("lake"):
    os.environ["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + os.environ["PATH"]


def run(*argv, capture=False):
    print("$", *argv, flush=True)
    result = subprocess.run(argv, text=True, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def project_sources():
    return sorted(Path("lean").rglob("*.lean"))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cache", action="store_true", help="fetch the pinned mathlib cache before building")
    p.add_argument("--skip-replay", action="store_true", help="run the build and audit only")
    options = p.parse_args()
    manifest = json.loads(Path("lake-manifest.json").read_text())
    revision = next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    print("Toolchain", Path("lean-toolchain").read_text().strip(), flush=True)
    print("Mathlib revision", revision, flush=True)
    run("lean", "--version")
    if options.cache:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "NConjecture")
    report = run("lake", "env", "lean", "Audit.lean", capture=True)
    modules = set(re.findall(r"^Module (\S+) \d+$", report, re.MULTILINE))
    sources = project_sources()
    expected = {".".join(f.relative_to("lean").with_suffix("").parts) for f in sources}
    if expected != modules:
        sys.exit("Source and audit modules differ: " + str(sorted(expected ^ modules)))
    if "Transitive axioms" not in report:
        sys.exit("Audit did not finish")
    print("All", len(modules), "source modules audited.", flush=True)
    if not options.skip_replay:
        run("lake", "env", "leanchecker", "-v", "--fresh", "NConjecture")
        print("Fresh-environment kernel replay passed.", flush=True)
    sha = sha256()
    for path in sorted(sources + [Path(n) for n in
                       ("Audit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py")]):
        sha.update(path.as_posix().encode("utf-8") + b"\x00" + sha256(path.read_bytes()).digest())
    print("Proof source SHA-256", sha.hexdigest(), flush=True)


if __name__ == "__main__":
    main()
