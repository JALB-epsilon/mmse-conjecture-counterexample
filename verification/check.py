#!/usr/bin/env python3
"""Offline consistency checks for the MMSE formal proof and archived records."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

from statements import FILES, source_digest

ROOT = Path(__file__).resolve().parents[1]


def require(flag, reason):
    if not flag:
        raise SystemExit(reason)


def read(name):
    return (ROOT / "verification" / name).read_text(encoding="utf-8")


def check_centers():
    """Reconcile the printed witness coordinates, the Python check and Lean."""
    paper = (ROOT / "paper/mmse-conjecture.tex").read_text(encoding="utf-8")
    table = paper.split(r"\label{three-cert}", 1)[1].split("Write $J_0", 1)[0]
    values = [int(n) for n in re.findall(r"-?\d{12,}", table)]
    require(len(values) == 14, "The three-site certificate table has changed.")
    centers = [values[0:10:2], values[1:10:2] + values[10:]]
    test = read("three-atoms-check.py")
    tested = [[int(x) for x in re.findall(r"-?\d{12,}", row)]
              for row in re.findall(r"check\(\[([-\d,\s]+)\]", test)]
    require(centers == tested, "The Python check uses different centers.")
    core = (ROOT / "lean/AKCore.lean").read_text(encoding="utf-8")
    require("def D : ℕ := 10^80" in core, "Unexpected formal coordinate scale.")
    for stem, printed in zip(("AKWitness", "AYWitness"), centers):
        lean = (ROOT / ("lean/" + stem + ".lean")).read_text(encoding="utf-8")
        formal = [int(n) for n in re.findall(r"-?\d{70,}", lean)]
        require("def R : ℕ := 10^55" in lean and len(formal) == len(printed),
                f"Unexpected formal witness parameters in {stem}.")
        # All distances multiplied by 10^80. The formal radius is 10^-55.
        require(all(abs(v - q * 10**68) + 10**25 < 10**69
                    for v, q in zip(formal, printed)),
                f"The formal cube for {stem} lies outside the printed cube.")
    print("Both Lean witness cubes are inside the corresponding printed cubes.")


def check_paper(names):
    path = ROOT / "paper" / "mmse-conjecture.tex"
    with zipfile.ZipFile(path.with_name("mmse-conjecture-arxiv.zip")) as z:
        require(z.namelist() == [path.name] and z.read(path.name) == path.read_bytes(),
                "The arXiv ZIP does not match the manuscript.")
    ids = {s.replace(r"\_", "_") for s in re.findall(r"\\id\{([^}]+)\}", path.read_text())}
    special = {"propext", "Classical.choice", "Quot.sound", "MMSE",
               "Referee.GaussianChannelConjecture"}
    cited = {"MMSE." + name for name in ids - special}
    require("MMSE.Audit.disproof" in cited and cited <= set(names),
            f"Check the Lean theorem names in the paper: {sorted(cited - set(names))}")
    print(f"Matched the submission ZIP and {len(cited)} cited Lean theorem names.")


def check_statements():
    report = read("statements.txt")
    require(report.count("Checking verification/") == len(FILES),
            "Unexpected number of supplemental checks.")
    for name in FILES:
        source = read(name + ".lean")
        marker = f"Checking verification/{name}.lean\n"
        require(report.count(marker) == 1, "Missing separate check for " + name)
        block = report.split(marker, 1)[1].split("Checking verification/", 1)[0]
        targets = re.findall(r"^#print axioms (\S+)$", source, re.M)
        results = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", block, re.M)
        require(targets and len(targets) == len(results), "Missing axiom results for " + name)
        for target, (actual, axioms) in zip(targets, results):
            require((actual == target or actual.endswith("." + target)) and
                    set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"},
                    "Unexpected statement record for " + target)
    require("Fresh kernel replay passed for the library and all six supplemental files." in report,
            "Missing supplemental replay.")
    require(report.endswith("Supplemental source SHA-256 " + source_digest() +
                            "\nAll six supplemental checks passed.\n"),
            "Incomplete statement record or altered supplemental sources.")
    print(f"Matched {len(FILES)} supplemental sources, axiom reports and fresh kernel replay.")


def check_translation(library_digest):
    base = ROOT / "verification" / "translation"
    modules = ("PublishedQuestion", "PublishedVerdict", "SourceClaim",
               "DecisionTest", "CenteredCheck")
    files = [m + ".lean" for m in (*modules, "TranslationAudit", "DependencyCheck")]
    files += ["README.md", "verify_translation.py", "negative_controls.py",
              "evidence/checks.txt", "evidence/lean4lean.txt", "evidence/controls.txt"]
    lines = []
    for name in sorted(files):
        p = base / name
        require(p.is_file() and not p.is_symlink(), f"Missing or linked file: {name}")
        lines.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {name}\n")
    require(read("translation/SHA256SUMS") == "".join(lines),
            "Translation inputs or evidence differ from the manifest.")

    checks = read("translation/evidence/checks.txt")
    require(checks.startswith(f"Library inputs {library_digest}\n"),
            "Translation check used a different library.")
    block = checks.partition("Checking TranslationAudit\n")[2].partition("Checking DependencyCheck\n")[0]
    targets = re.findall(r"^#print axioms (\S+)$", read("translation/TranslationAudit.lean"), re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", block, re.M)
    require(len(set(targets)) == 9 and [n for n, _ in reports] == targets,
            "Missing translation axiom reports.")
    for name, axioms in reports:
        require(set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"},
                "Unexpected axioms for " + name)
    require("Direct library declarations used by the conditional-expectation verdict "
            "[MMSE.countable_counterexample]" in checks and
            re.search(r"^Two formulations visited \d+ declarations from 0 MMSE modules", checks, re.M),
            "Missing dependency check for the conjecture.")
    require(sorted(re.findall(r"^replaying (\w+)$", checks, re.M)) == sorted(modules)
            and "replaying PublishedVerdict with --fresh" in checks
            and checks.endswith("All requested checks passed.\n"), "Missing translation replay.")
    other = read("translation/evidence/lean4lean.txt")
    require("Lean4Lean replayed 16 project declarations from an empty environment." in other
            and "Checked 55688 declarations including dependencies" in other,
            "Missing independent translation replay.")
    controls = read("translation/evidence/controls.txt")
    require(controls.count("proof rejected at line") == 4 and
            "Four temporary questions compiled. The unchanged Lean proof failed on each." in controls,
            "Incomplete negative controls.")
    print("Matched both formulations, nine axiom reports, kernel and Lean4Lean replays"
          " and four negative controls.")


def main():
    check_centers()
    sources = sorted((ROOT / "lean").rglob("*.lean"))
    files = sources + [ROOT / file for file in (
        "Audit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"
    )]
    digest = hashlib.sha256()
    for src in sorted(files):
        require(src.is_file() and not src.is_symlink(), f"Missing or linked input: {src.name}")
        digest.update(src.relative_to(ROOT).as_posix().encode("utf-8") + b"\0")
        digest.update(hashlib.sha256(src.read_bytes()).digest())

    build = read("clean-build.txt")
    require(build.rstrip().endswith("Proof source SHA-256 " + digest.hexdigest()),
            "The proof source digest differs from the archived build.")
    require(f"All {len(sources)} source modules audited." in build,
            "Module count differs from the archived audit.")
    require("Fresh-environment kernel replay passed." in build, "Missing replay record.")
    found = re.findall(r"Transitive axioms \[([^]]+)\]", build)
    require(len(found) == 1 and set(found[0].split(", ")) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Unexpected transitive axioms.")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    principal = re.findall(r"^#check (\S+)$", audit, re.MULTILINE)
    printed = re.findall(r"^Standard signature (\S+) ", build, re.MULTILINE)
    require(principal and sorted(principal) == sorted(printed), "Signature audit differs.")
    replay = read("lean4lean.txt")
    require(f"All {len(sources)} modules replayed with Lean4Lean." in replay,
            "Lean4Lean coverage differs.")
    native = re.search(r"Checked (\d+) declarations \((\d+) theorem constants\)"
                       r" in (\d+) modules", build)
    independent = re.search(r"Lean4Lean replayed (\d+) project", replay)
    require(native and independent and int(native[3]) == len(sources) and
            int(native[1]) - int(independent[1]) == replay.count("Skipping compiler-generated"),
            "Native and Lean4Lean coverage do not reconcile.")
    names = read("theorems.txt").splitlines()
    require(set(principal) <= set(names), "Missing a principal export.")
    check_paper(names)
    check_statements()
    check_translation(digest.hexdigest())
    coverage = json.loads(read("coverage.json"))
    require(len(names) == len(set(names)) == coverage["requested_roots"]
            == coverage["exported_roots"], "Public theorem inventory differs.")
    external = read("external.txt")
    require(coverage["sha256"] in external and
            "All three readers accepted the public-theorem export." in external,
            "External reader record differs.")
    require("declarations with no errors" in read("nanoda_bin.txt"), "Missing Nanoda check.")
    for tool in ("con-ron", "con-leche"):
        require(re.search(r"accepted \d+ declarations \(--verified\)", read(tool + ".txt")),
                "Missing verified-mode result for " + tool)
    print(f"Matched {len(sources)} modules, {len(principal)} principal statements"
          f" and {len(names)} public theorem exports.")
    print("Proof source SHA-256", digest.hexdigest())


if __name__ == "__main__":
    main()
