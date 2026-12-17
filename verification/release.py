#!/usr/bin/env python3
"""Check that the advertised manuscript, local tag and GitHub main agree."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPO = "JALB-epsilon/mmse-conjecture-counterexample"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local", action="store_true", help="Skip the live comparison with GitHub")
    ap.add_argument("--zip", type=Path, help="Also compare the submission file with the tagged ZIP")
    args = ap.parse_args()
    require(Path(git("rev-parse", "--show-toplevel")).resolve() == ROOT, "Run in the standalone Git repository.")
    require(not git("status", "--porcelain"), "Check the release in a clean working tree.")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    tag = re.findall(r'^version: "(manuscript-\d{4}-\d{2}-\d{2}-r\d+)"$', citation, re.M)
    require(len(tag) == 1, "Missing manuscript version in CITATION.cff.")
    tag = tag[0]
    require(f"[{tag}](https://github.com/{REPO}/tree/{tag})" in readme, "README and citation disagree.")
    ref = "refs/tags/" + tag
    head = git("rev-parse", "HEAD")
    require(git("rev-parse", "refs/heads/main") == head, "Local main differs from HEAD.")
    require(git("cat-file", "-t", ref) == "tag", f"Expected an annotated tag for {tag}.")
    require(git("rev-parse", ref + "^{commit}") == head, f"Stale tag {tag}.")
    subprocess.run([sys.executable, "-B", "verification/check.py"], cwd=ROOT, check=True)
    if args.zip:
        require(args.zip.read_bytes() == (ROOT / "paper/mmse-conjecture-arxiv.zip").read_bytes(),
                "The proposed upload differs from the tagged archive.")
        print("Upload ZIP matches the tagged archive.")
    print(f"Local main and {tag} agree at {head}.", flush=True)
    if args.local:
        print("Local checks only. GitHub was not queried.")
        return
    url = git("remote", "get-url", "origin").removesuffix(".git")
    require(url in ("https://github.com/" + REPO, "git@github.com:" + REPO,
                    "ssh://git@github.com/" + REPO), "Check the GitHub origin.")
    lines = git("ls-remote", "origin", "refs/heads/main", ref, ref + "^{}")
    remote = {k: v for v, k in (line.split() for line in lines.splitlines())}
    require(remote.get("refs/heads/main") == head, "GitHub main differs from local main.")
    require(remote.get(ref) == git("rev-parse", ref) and remote.get(ref + "^{}") == head,
            f"GitHub tag {tag} is missing or differs from the local annotated tag.")
    print(f"GitHub main and {tag} agree at {head}.")


if __name__ == "__main__":
    main()
