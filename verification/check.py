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


def manuscript():
    """Read the master and its numbered inputs in the order used by TeX."""
    directory = ROOT / "paper"
    master = "mmse-conjecture.tex"
    paths = {p.name: p for p in directory.glob("*.tex")}
    require(master in paths and all(p.is_file() and not p.is_symlink() for p in paths.values()),
            "Missing or linked manuscript source.")
    sources = {k: p.read_bytes() for k, p in paths.items()}
    text = sources[master].decode("utf-8")
    pattern = re.compile(r"^\\input\{(\d\d_[a-z_]+\.tex)\}$", re.M)
    parts = pattern.findall(text)
    require([p[:2] for p in parts] == [f"{i:02d}" for i in range(20)] and
            set(sources) == {master, *parts}, "Check the ordered inputs 00 through 19.")
    full = pattern.sub(lambda m: sources[m[1]].decode("utf-8"), text)
    require(not re.search(r"\\(?:input|include|includegraphics|bibliography|write18|openout)\b", full),
            "Unexpected additional input or output in the manuscript.")
    archive = directory / "mmse-conjecture-arxiv.zip"
    with zipfile.ZipFile(archive) as z:
        require(z.namelist() == [master, *parts] and
                all(z.read(k) == v for k, v in sources.items()),
                "The arXiv ZIP does not match the manuscript.")
    digest = hashlib.sha256()
    for name, data in sorted(sources.items()):
        digest.update(name.encode("utf-8") + b"\0" + hashlib.sha256(data).digest())
    print(f"Matched all {len(sources)} LaTeX sources to the arXiv ZIP.")
    return full, digest.hexdigest()


def check_centers(paper):
    """Reconcile the printed witness coordinates, the Python check and Lean."""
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


def check_paper(names, tex, tex_hash):
    path = ROOT / "paper" / "mmse-conjecture.tex"
    from full.verify_all import digest as combined_digest

    archive = path.with_name("mmse-conjecture-arxiv.zip")
    proof_hash = combined_digest()
    formal = tex.partition(r"\section{Formal verification}")[2].partition(r"\appendix")[0]
    require(r"\texttt{" + proof_hash[:16] + "}" in formal, "Stale Lean digest in Section 15.")
    repo = "https://github.com/JALB-epsilon/mmse-conjecture-counterexample"
    targets = {url for url in re.findall(r"\\href\{([^}]+)\}", formal) if url.startswith(repo)}
    require(targets == {repo, repo + "/blob/main/verification/RESULTS.md",
                        repo + "/tree/main/verification/full",
                        repo + "/blob/main/verification/translation/PublishedVerdict.lean",
                        repo + "/blob/main/verification/full/evidence/kernel.txt"},
            "Check the manuscript links to the MMSE repository.")
    history = (ROOT / "HISTORY.md").read_text(encoding="utf-8")
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    urls = set(re.findall(r"^    url: (https://doi.org/\S+)$", citation, re.M))
    require({"https://doi.org/10.5281/zenodo.24962788", "https://doi.org/10.1137/1140027"} <= urls,
            "Review the versioned references in CITATION.cff.")
    for url in sorted(urls):
        require(r"\href{" + url + "}" in tex and "](" + url + ")" in readme,
                "Reference missing from the paper or README: " + url)
    require(r"\cite[Theorem~1.1(b)]{yamana}" in tex and r"\bibitem{yamana}" in tex,
            "Review the reference to Yamana's identification theorem.")
    require(r"\cite[p.~245]{bms}" in tex and r"\bibitem{bms}" in tex
            and r"\cite{bmsgauss}" in tex and "https://arxiv.org/abs/2612.20988" in tex,
            "Review the citations for the original question and the Gaussian construction.")
    require(proof_hash in history, "Unexpected combined source hash in HISTORY.md.")
    require(tex_hash in history, "The LaTeX source digest differs from HISTORY.md.")
    for item in (path.with_suffix(".pdf"), archive):
        checksum = hashlib.sha256(item.read_bytes()).hexdigest()
        require(checksum in history, "Update HISTORY.md for " + item.name)
    print("Combined Lean source SHA-256", proof_hash)
    ids = {s.replace(r"\_", "_") for s in re.findall(r"\\id\{([^}]+)\}", tex)}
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


def check_combined(library_theorems):
    from full.verify_all import ADDITIONAL, digest, files

    base = ROOT / "verification/full"
    records = ("kernel.txt", "readers.txt", "lean4lean.txt", "trust.txt", "coverage.json",
               "nanoda_bin.txt", "con-ron.txt", "con-leche.txt", "additional-public.txt",
               "dependencies.txt")
    paths = ["AllSafeExport.lean", "AuditAll.lean", "PacketBounds.lean", "LocalContour.lean",
             "GroupTails.lean", "ResidueWindow.lean",
             "DensityMinimum.lean", "DensityVerdict.lean", "ExactResidue.lean", "ProofGraph.lean",
             "verify_all.py", "check_readers.py", "inventory.py", "README.md"]
    paths.extend("evidence/" + name for name in records)
    checksums = []
    for name in sorted(paths):
        p = base / name
        require(p.is_file() and not p.is_symlink(), f"Missing or linked verification file: {name}")
        checksums.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {name}\n")
    require(read("full/SHA256SUMS") == "".join(checksums),
            "Combined check differs from its manifest.")

    def evidence(name):
        return read("full/evidence/" + name)

    graph = evidence("dependencies.txt")
    roots = re.findall(r"^Root (\S+) reaches \d+ declarations, (\d+) project declarations in "
                       r"(\d+) project modules$", graph, re.M)
    for name in ("PublishedQuestion.ConjectureOne", "SourceClaim.Conjecture1",
                 "DensityAudit.witness", "DensityAudit.least"):
        require((name, "0", "0") in roots, "Library dependency in the separate statement or calculation.")
    require(len(roots) == 8 and graph.count("Axioms [Quot.sound, Classical.choice, propext]") == 8
            and "Direct project references #[MMSE.countable_counterexample]\n" in graph
            and ("TranslationCheck.published_conjecture_false", "1813", "154") in roots
            and ("TranslationCheck.verdict", "1816", "154") in roots
            and ("DensityAudit.verified", "1812", "153") in roots
            and ("MMSE.Audit.disproof", "1824", "159") in roots, "Dependency trace differs.")

    kernel = evidence("kernel.txt")
    readers = evidence("readers.txt")
    header = "Lean source SHA-256 " + digest() + "\n"
    require(kernel.startswith(header) and readers.startswith(header), "Combined proof inputs differ.")
    require(re.findall(r"^Checking (verification/\S+\.lean)$", kernel, re.M) ==
            [p.relative_to(ROOT).as_posix() for p in files()[465:]], "Combined build list differs.")
    require("replaying FullProof with --fresh" in kernel and
            kernel.endswith("Fresh kernel replay passed for the library and all 18 additional proof modules.\n"),
            "Missing combined kernel replay.")
    for source in ADDITIONAL:
        for short in re.findall(r"^#print axioms (\S+)$", read("full/" + source + ".lean"), re.M):
            suffix = f"{short}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(any(line.endswith("." + suffix) or line == "'" + suffix
                        for line in kernel.splitlines()),
                    "Missing axiom report for " + short)

    safe = json.loads(evidence("coverage.json"))
    count = safe["inventory"]
    require(count == safe["exported_project_declarations"] == sum(safe["types"].values())
            and safe["modules"] == len(files()) and not safe["missing_by_kind"]
            and set(safe["transitive_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "Incomplete combined export coverage.")
    extra = evidence("additional-public.txt").splitlines()
    require(extra == sorted(set(extra)) and set(extra).isdisjoint(library_theorems)
            and len(extra) + len(library_theorems) == safe["declared_public_theorems"]
            and {"TranslationCheck.published_conjecture_false", "TranslationCheck.verdict",
                 "Paper.theorem_one", "Paper.theorem_one_with_tails",
                 "MMSE.Inverse.heavy_normalized_failure", "MMSE.Inverse.Pattern.Paper.packet_upper",
                 "MMSE.Inverse.Mellin.ResidueWindow.cancellation_rate",
                 "DensityAudit.least", "DensityAudit.verified", "ResidueAudit.uniform_limit",
                 "MMSE.Inverse.Pattern.Paper.residual_upper", "MMSE.Inverse.Pattern.Paper.normalized_gap",
                 "MMSE.Low.Primitive.Region.small_periods_local"} <= set(extra),
            "Combined public theorem list differs.")
    replay = evidence("lean4lean.txt")
    counts = re.findall(r"^(\w+) (\d+)$", replay, re.M)
    require("Lean4Lean replayed " + str(count) + " project declarations" in replay
            and replay.count("Skipping compiler-generated unsafe runtime code") == 4
            and (("FullProof", "0") in counts) and len(counts) == len(files()) + 1
            and {m for m, _ in counts} == {p.stem for p in files()} | {"FullProof"}
            and sum(int(value) for _, value in counts) == count, "Inconsistent combined Lean4Lean inventory.")
    trust = evidence("trust.txt")
    require(f"Checked {len(files())} modules, {count} safe roots and "
            f"{safe['declared_public_theorems']} public theorem names." in trust
            and trust.count("runtime entry ") == 4 and trust in readers
            and set(re.findall(r"^runtime entry (\S+)$", trust, re.M)) ==
            set(re.findall(r"^Skipping compiler-generated unsafe runtime code (\S+)$", replay, re.M))
            and "transitive axioms [propext, Classical.choice, Quot.sound]" in trust, "Inconsistent dependency audit.")
    require(safe["sha256"] in readers and
            readers.endswith("All safe declarations accounted for. All three readers accepted the export.\n"),
            "Missing combined reader evidence.")
    for name in ("nanoda_bin", "con-ron", "con-leche"):
        pattern = (r"Checked \d+ declarations with no errors" if name == "nanoda_bin" else
                   r"accepted \d+ declarations \(--verified\)")
        verdict = re.search(pattern, evidence(name + ".txt"))
        require(verdict and name + " " + verdict.group() in readers, "Reader log mismatch for " + name)
    print(f"Matched {len(files())} proof modules and all {count} safe declarations in the combined export.")


def main():
    tex, tex_hash = manuscript()
    check_centers(tex)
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
    check_paper(names, tex, tex_hash)
    check_statements()
    check_translation(digest.hexdigest())
    check_combined(names)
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
    print("Library proof source SHA-256", digest.hexdigest())


if __name__ == "__main__":
    main()
