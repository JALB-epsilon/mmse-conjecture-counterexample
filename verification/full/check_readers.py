#!/usr/bin/env python3
"""Check all safe declarations, including private lemmas and generated proofs."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from verify_all import HERE, ROOT, VERIFY, digest, files, invoke, require
from external import check_export

EXPORT_MODULE = "c1c154a1b5d308acb6db78f9bfe8663c7f06c2e7ea288b31ff4e70f0225af704"


def prepare(source, out):
    module = source / "Export.lean"
    require(hashlib.sha256(module.read_bytes()).hexdigest() == EXPORT_MODULE,
            "Check the lean4export revision")
    driver = out / "driver"
    driver.mkdir()
    for p in (module, HERE / "AllSafeExport.lean", ROOT / "lean-toolchain", source / "LICENSE"):
        shutil.copyfile(p, driver / p.name)
    (driver / "lakefile.toml").write_text(
        'name = "mmse_extra_export"\n'
        'defaultTargets = ["safe_export"]\n\n'
        '[[lean_lib]]\nname = "Export"\n\n'
        '[[lean_exe]]\nname = "safe_export"\n'
        'root = "AllSafeExport"\nsupportInterpreter = true\n')
    with (out / "compile.txt").open("wb") as f:
        subprocess.run(["lake", "build", "safe_export"], cwd=driver, stdout=f,
                       stderr=subprocess.STDOUT, check=True)
    return driver / ".lake/build/bin/safe_export"


def readers(bins, out, ndjson):
    config = {
        "export_file_path": str(ndjson),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_to_stdout": True, "print_success_message": True,
    }
    path = out / "nanoda.json"
    path.write_text(json.dumps(config, indent=2) + "\n")
    env = dict(os.environ, CON_LECHE_VERBOSE="1")
    for name in ("nanoda_bin", "con-ron", "con-leche"):
        flags = [path] if name == "nanoda_bin" else ["--verified", "--jobs=3", "--progress=40000", ndjson]
        log = out / (name + ".txt")
        with log.open("wb") as f:
            subprocess.run([bins / name, *flags], env=env, stdout=f, stderr=subprocess.STDOUT, check=True)
        result = log.read_text()
        verdict = (r"Checked \d+ declarations with no errors" if name == "nanoda_bin" else
                   r"accepted \d+ declarations \(--verified\)")
        m = re.search(verdict, result)
        require(m, "Missing verdict from " + name)
        print(name, m.group(), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", required=True, type=Path, help="Directory from verify_all.py")
    ap.add_argument("--out", required=True, type=Path, help="New output directory")
    ap.add_argument("--lean4lean", required=True, type=Path, help="Prepared project_replay executable")
    ap.add_argument("--exporter-src", required=True, type=Path, help="Pinned lean4export source directory")
    ap.add_argument("--bin-dir", required=True, type=Path, help="Directory containing the three readers")
    a = ap.parse_args()
    build, out = a.build.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=str(build), MMSE_VERIFY_OUTPUT=str(out))
    env.pop("MMSE_LIST_ONLY", None)
    start = digest()
    require((build / "source.sha256").read_text().strip() == start, "Rebuild these Lean sources")
    print("Lean source SHA-256", start, flush=True)
    modules = [p.stem for p in files()]
    log = out / "lean4lean.txt"
    invoke(env, a.lean4lean.resolve(), "FullProof", *modules, log=log)
    record = log.read_text()
    require(record.count("Skipping compiler-generated unsafe runtime code") == 4,
            "Unexpected runtime exclusions")
    print("\n".join(record.splitlines()[-2:]), flush=True)
    verify = out / "trust.txt"
    invoke(env, "lean", "-DwarningAsError=true", HERE / "AuditAll.lean", log=verify)
    print(verify.read_text(), end="", flush=True)
    public = out / "public.txt"
    names = set(public.read_text().splitlines())
    require(set((VERIFY / "theorems.txt").read_text().splitlines()) <= names,
            "Library theorem missing")
    inventory = out / "inventory.json"
    ndjson = out / "all.ndjson"
    exporter = prepare(a.exporter_src.resolve(), out)
    print("Exporting every safe local declaration and its dependencies.", flush=True)
    invoke(env, exporter, inventory, "FullProof", *modules, log=ndjson)
    rows = json.loads(inventory.read_text())
    counts = Counter(row["module"] for row in rows)
    require(set(counts) == set(modules), "Export module set differs")
    for m, count in counts.items():
        require(f"{m} {count}" in record.splitlines(), "Lean4Lean count differs for " + m)
    require(f"Lean4Lean replayed {len(rows)} project declarations" in record, "Lean4Lean total differs")
    require(f"Checked {len(modules)} modules, {len(rows)} safe roots and {len(names)} public theorem names."
            in verify.read_text(), "Audit counts differ")
    coverage = check_export(ndjson, sorted(names))
    result = out / "coverage.json"
    subprocess.run([sys.executable, "-B", HERE / "inventory.py", inventory, ndjson,
                    public, result, "--all"], check=True)
    info = json.loads(result.read_text())
    require(coverage["sha256"] == info["sha256"] and coverage["exported_roots"] == len(names),
            "Export coverage records differ")
    readers(a.bin_dir.resolve(), out, ndjson)
    require(digest() == start, "Lean sources changed while checking")
    require(hashlib.sha256(ndjson.read_bytes()).hexdigest() == info["sha256"], "Export changed")
    print("All safe declarations accounted for. All three readers accepted the export.")


if __name__ == "__main__":
    main()
