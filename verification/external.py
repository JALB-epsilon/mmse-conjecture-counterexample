#!/usr/bin/env python3
"""Export every public theorem from the audited modules and check its dependency closure."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "5d86aa4032284a5242470e95fbe25f1ff506763d"
REQUIRED_ROOTS = {
    "MMSE.Audit.common_noise_counterexample",
    "MMSE.Audit.normalized_three_site_example",
    "MMSE.conjecture_one_false",
    "MMSE.countable_counterexample",
    "MMSE.analytic_counterexample",
    "MMSE.local_counterexample",
    "MMSE.countable_counterexample_entropy",
    "MMSE.analytic_counterexample_entropy",
    "MMSE.finite_reference",
    "MMSE.finite_compact_iff",
    "MMSE.bounded_transfer",
    "MMSE.gaussian_mixture_recovery",
    "MMSE.entropy_area",
    "MMSE.finite_compact_entropy",
    "MMSE.infinite_samples",
    "MMSE.finite_two_limits",
    "MMSE.bounded_power",
    "MMSE.generic_design",
    "MMSE.fixed_design",
    "MMSE.three_site_generic_channel",
    "MMSE.three_site_bad_eight_example",
    "MMSE.three_site_sample_example",
    "MMSE.three_site_example",
    "MMSE.posterior_integral",
    "MMSE.Audit.disproof",
    "MMSE.Audit.decoder_minimum",
    "MMSE.Audit.unit_variance",
    "MMSE.Inverse.normalized_failure",
    "MMSE.Inverse.centered_failure",
    "MMSE.Inverse.mmse_continuous",
    "MMSE.Inverse.recenter_mmse",
    "MMSE.Inverse.dilate_mmse",
    "MMSE.Inverse.countable_failure",
    "MMSE.Inverse.unbounded_synthesis",
    "MMSE.Inverse.countable_counterexample_of_synthesis",
    "MMSE.Inverse.Placement.countable_of_iteration",
    "MMSE.Inverse.inversion",
    "MMSE.Inverse.sector_conversion",
    "MMSE.Inverse.prepared_bound",
    "MMSE.Inverse.synthesis_of_complex",
    "MMSE.Inverse.local_approx",
    "MMSE.Inverse.local_quadrature",
    "MMSE.Inverse.Pattern.complex_batch",
    "MMSE.Inverse.Pattern.local_inverse",
    "MMSE.Inverse.Pattern.analytic_score",
    "MMSE.Inverse.Pattern.moving_lower",
    "MMSE.Inverse.Pattern.pair_nonzero",
    "MMSE.Inverse.Mellin.asymptotic",
    "MMSE.Inverse.exists_pattern",
    "MMSE.Heat.mmse_smooth",
    "MMSE.Heat.smooth_entire_density",
    "MMSE.Heat.congruent_of_smooth",
    "MMSE.Inverse.heat_failure",
    "MMSE.Heat.close_to_normal",
    "MMSE.Heat.common_mass",
    "MMSE.Heat.density_lower",
    "MMSE.Low.flat_contour",
    "MMSE.Low.pole_test",
    "MMSE.Low.flat_identity",
    "MMSE.Low.Model.compare_radii",
    "MMSE.Low.Model.compare_ends",
    "MMSE.Low.Model.oriented",
    "MMSE.Low.exact_model",
    "MMSE.Low.finite_reduction",
    "MMSE.Low.finite_flat",
    "MMSE.Low.near_zero",
    "MMSE.finite_law_resolution",
    "MMSE.finite_law_infinite",
    "MMSE.uniform_leading",
    "MMSE.Horizon.finite_expand",
    "MMSE.High.sharp_finite",
    "MMSE.Sampling.dim_bad",
    "MMSE.Sampling.dim_bad_fixed",
    "MMSE.Sampling.simultaneous",
    "MMSE.Sampling.fixed",
    "MMSE.SamplingLaw.compact_representation",
    "MMSE.SamplingLaw.Representation.subset_eq",
    "MMSE.SamplingLaw.Representation.flat_global",
    "MMSE.SamplingLaw.compact_infinite",
    "MMSE.SamplingLaw.compact_flat",
    "MMSE.SamplingLaw.Mix.minimum_infinite",
    "MMSE.SamplingLaw.Mix.common_infinite",
    "MMSE.SamplingLaw.Mix.finite_infinite",
    "MMSE.Heat.entropy_deriv",
    "MMSE.Heat.entropy_integrable",
    "MMSE.Heat.entropy_sub_eq_integral",
    "MMSE.Heat.mmse_iff_entropy",
    "MMSE.Heat.mmse_infinite_of_entropy",
    "MMSE.three_site_order_lower_bound",
    "MMSE.three_site_sample_lower_bound",
    "MMSE.three_site_generic_threshold",
    "MMSE.three_site_bad_eight_open",
    "MMSE.Three.Witness.checked",
    "MMSE.Three.Witness.eighth",
}

def check_roots(names):
    if (len(names) != len(set(names)) or
            any(not n or any(c.isspace() for c in n) or ":" in n for n in names)):
        raise ValueError("Unexpected output from public theorem enumeration.")
    missing = REQUIRED_ROOTS.difference(names)
    if missing:
        raise ValueError("Missing required public roots: " + ", ".join(sorted(missing)))


def check_export(path, names):
    """Match requested roots to theorem records. The readers type-check their proofs."""
    check_roots(names)
    # Roots.lean admits only names that round-trip through String.toName.
    # Keep components separate so a single string "A.b" cannot stand for A.b.
    wanted = {tuple(n.split(".")): n for n in names}
    table = {0: ()}  # Lean's anonymous name
    found = set()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header).get("meta", {})
        if (meta.get("format", {}).get("version") != "3.1.0" or
                meta.get("lean", {}).get("githash") != LEAN_COMMIT):
            raise ValueError("Unexpected Lean commit or export format.")
        for line_no, raw in enumerate(stream, 2):
            digest.update(raw)
            record = json.loads(raw)
            if "in" in record:
                idx = record["in"]
                part = record.get("str", record.get("num"))
                if (type(idx) is not int or idx <= 0 or idx in table or
                        not isinstance(part, dict) or part.get("pre") not in table):
                    raise ValueError(f"Invalid name index on line {line_no}.")
                key = part.get("str") if "str" in record else part.get("i")
                if type(key) is not (str if "str" in record else int):
                    raise ValueError(f"Invalid name component on line {line_no}.")
                table[idx] = table[part["pre"]] + (key,)
            elif "thm" in record:
                thm = record["thm"]
                if (not isinstance(thm, dict) or
                        any(type(thm.get(k)) is not int or thm[k] < 0
                            for k in ("name", "type", "value")) or thm["name"] not in table):
                    raise ValueError(f"Incomplete theorem record on line {line_no}.")
                name = wanted.get(table[thm["name"]])
                if name is not None:
                    if name in found:
                        raise ValueError(f"Duplicate theorem record for {name}.")
                    found.add(name)
    missing = set(names) - found
    if missing:
        sample = ", ".join(sorted(missing)[:5])
        if len(missing) == 1:
            raise ValueError(f"Missing 1 exported theorem record for {sample}.")
        raise ValueError(f"Missing {len(missing)} exported theorem records, including {sample}.")
    return {"requested_roots": len(names), "exported_roots": len(found),
            "sha256": digest.hexdigest(), "meta": meta}


def run(*args, **kwargs):
    return subprocess.run([str(a) for a in args], cwd=ROOT, check=True, **kwargs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exporter", type=Path, required=True, help="Pinned lean4export executable")
    p.add_argument("--bin-dir", type=Path, required=True, help="Directory containing nanoda_bin, con-ron and con-leche")
    p.add_argument("--out", type=Path, required=True, help="New output directory for a large export and logs")
    args = p.parse_args()
    path = args.out.expanduser().resolve()
    bins = args.bin_dir.expanduser().resolve()
    exporter = args.exporter.expanduser().resolve()
    for binary in [exporter, *(bins / n for n in ("nanoda_bin", "con-ron", "con-leche"))]:
        if not binary.is_file() or not os.access(binary, os.X_OK):
            raise SystemExit(f"Missing executable {binary}")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ.get("PATH", "")
    path.mkdir(parents=True, exist_ok=False)
    run("lake", "build", "RConjecture")
    run("lake", "env", "lean", "Audit.lean", stdout=subprocess.DEVNULL)
    output = run("lake", "env", "lean", "verification/Roots.lean",
                 stdout=subprocess.PIPE, encoding="utf-8").stdout
    names = output.splitlines()
    check_roots(names)
    (path / "theorems.txt").write_text(output, encoding="utf-8")
    print(f"Exporting {len(names)} public theorems and dependencies.", flush=True)
    ndjson = path / "theorems.ndjson"
    with ndjson.open("wb") as out:
        run("lake", "env", exporter, "RConjecture", "--", *names, stdout=out)
    report = check_export(ndjson, names)
    (path / "coverage.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Found {report['exported_roots']} requested theorem records. SHA-256 {report['sha256']}", flush=True)
    config = {
        "export_file_path": str(ndjson),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_to_stdout": True, "print_success_message": True,
    }
    config_path = path / "nanoda.json"
    config_path.write_text(json.dumps(config, indent=2), encoding="utf-8")
    os.environ["CON_LECHE_VERBOSE"] = "1"
    for tool in ("nanoda_bin", "con-ron", "con-leche"):
        flags = [config_path] if tool == "nanoda_bin" else ["--verified", "--jobs=3", "--progress=40000", ndjson]
        print(f"Checking with {tool}", flush=True)
        with (path / f"{tool}.txt").open("wb") as log:
            run(bins / tool, *flags, stdout=log, stderr=subprocess.STDOUT)
        print((path / f"{tool}.txt").read_text(encoding="utf-8").splitlines()[-1], flush=True)
    print("All three readers accepted the public-theorem export.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode or 1)
