# Formal verification

## Disproof of Conjecture 1

The [Lean statement](translation/PublishedQuestion.lean) defines MMSE by conditional expectation in a Gaussian channel. The [disproof](translation/PublishedVerdict.lean) uses two fixed centered laws of variance one whose curves agree for every real signal-to-noise ratio `s ≥ 0`. The laws differ even up to reflection. The [second formulation](translation/SourceClaim.lean) minimizes risk over all Borel estimators.

Five proof checkers verified this formalization. The [Lean kernel](full/evidence/kernel.txt) replayed the combined proof. [Lean4Lean](full/evidence/readers.txt) checked the safe declarations in a fresh environment. Nanoda, con-ron and con-leche each read the same export of those declarations and their dependencies. The [statement audit](ADVERSARIAL.md) tracks the hypotheses, the order of the quantifiers and the scope of the earlier positive results.

The construction draws on the idea of cancellation across scales in my [earlier answer](https://arxiv.org/abs/2612.20988) to the [Gaussian characterization question of Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027). The MMSE proofs import only this project's Lean modules and Mathlib. [Section 1.4](../paper/01_introduction.tex#L230-L296) explains the connection.

## Library results

The project uses [Lean 4.29.0-rc3](https://github.com/leanprover/lean4/releases/tag/v4.29.0-rc3), commit `5d86aa4032284a5242470e95fbe25f1ff506763d`, and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/e8ea1afc32790ce1d4e1a4e45cc412ba9388716b) at `e8ea1afc32790ce1d4e1a4e45cc412ba9388716b`. All verification runs below succeeded on the sources in this package.

| Check | Scope and result | Evidence |
|---|---|---|
| Clean build and Lean kernel replay | All 465 project modules rebuilt from source using cached pinned dependencies. The complete root `RConjecture` passed `leanchecker -v --fresh`. | [Build, public statements and replay](clean-build.txt) |
| Axioms and signatures | 6,395 project declarations, including generated constants. The transitive axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`. All 24 principal theorem statements use only constants from Init and Mathlib. | [Audit source](../Audit.lean) |
| Lean4Lean | 6,391 safe project declarations checked in an empty environment. The checker processed 63,932 declarations including dependencies. | [Driver log](lean4lean.txt) |
| Export coverage | Every one of 3,514 public, non-internal theorem names had a theorem record with a type and proof. | [Names](theorems.txt) · [Counts and export hash](coverage.json) |
| Nanoda | 65,321 declarations checked using a three-axiom allowlist. | [Log](nanoda_bin.txt) |
| con-ron and con-leche | Each accepted 63,126 declarations in verified mode. | [con-ron](con-ron.txt) · [con-leche](con-leche.txt) |

Lean4Lean skips 4 compiler-generated runtime helpers named `_unsafe_rec`. The full Lean audit counts these declarations. Their names appear at the top of the [driver log](lean4lean.txt). The driver rejects any other unsafe or partial project declaration. The export includes the dependencies of the public theorems, including private lemmas. The numerical counts differ across formats because the readers count inductive blocks, generated declarations and prelude records differently. The two comparator implementations share a design. These checks verify formal proof terms. Evaluating the correspondence between a mathematical question and the statement remains a separate task.

## Combined replay

The [combined check](full/README.md) includes the six supplements, five translation modules and seven files on high moments, analytic estimates and minimum risk, for a total of 483 proof modules. The [combined run](full/evidence/readers.txt) covered all 6,654 safe project declarations, including 3,606 public theorem names. The export also contains their dependencies. Nanoda checked 66,472 declarations. Con-ron and con-leche each accepted 64,275 in verified mode. The table above describes the original library run. The [chronology](../HISTORY.md) gives the scope and date of each check.

The pinned toolchain predates Lean kernel changes on [opaque declarations](https://github.com/leanprover/lean4/pull/14498), [nested auxiliary types](https://github.com/leanprover/lean4/pull/14616), [equality caching](https://github.com/leanprover/lean4/pull/14806) and [proposition checking](https://github.com/leanprover/lean4/pull/14807). The separate replays use the pinned Lean4Lean revision and the external readers distributed with Lean 4.36.0. The release number of the readers refers to the binaries used to check the export.

## Statement checks

The [manuscript guide](RESULTS.md) links all 19 numbered results to their formal arguments and identifies differences in intermediate estimates and hypotheses.

The [statement audit](ADVERSARIAL.md) connects Conjecture 1 to its Lean negation and compares the conditional expectation with optimization over all Borel estimators. After the build, run `python3 verification/statements.py --replay` to reproduce the [supplemental checks](statements.txt). Four files check the statements of the results. Two more verify the Gaussian equality case in Section 1.4 and the residue comparison in Section 5.3. The command compiles all six files in a temporary directory, checks their axiom reports and runs `leanchecker -v --fresh` on a root importing the library and all six files. Omit `--replay` for typechecking and the axiom reports alone.

The supplemental source digest covers the six Lean files and `statements.py`. These files are separate from the library counts and public-theorem export above. `python3 verification/check.py` checks both source digests and the correspondence of the stored results with the sources.

The audit and replay tools adapt the [earlier Gaussian project](https://github.com/JALB-epsilon/bms-gaussian-counterexample/tree/4c8149c4e0dba3d13af1f0c624f595b44a06b40b). The [Gaussian paper](https://arxiv.org/abs/2612.20988) supplied the [idea of cancellation across scales](../README.md#connection-to-the-gaussian-counterexample) while preserving positive masses. The MMSE proof is independent. Mathlib is the only direct package dependency.

## Translation of the conjecture

The [statement guide](translation/README.md) compares the published question with a [conditional-expectation formulation](translation/PublishedQuestion.lean) and a [minimum over estimators](translation/SourceClaim.lean). Each formulation imports only Mathlib. Their disproofs use the same construction. After building the library, run `python3 verification/translation/verify_translation.py . --fresh` to check both and `python3 verification/translation/negative_controls.py .` to test four altered statements. These additional files have a [separate manifest](translation/SHA256SUMS).

## Clean check

From the package root with Python 3.9 or later, Git and elan installed, use

```sh
python3 verify.py --cache
```

With a populated dependency cache, omit `--cache`. The recorded run used the local project sources with a pinned dependency cache and an empty project build directory. The script fails if a module in `lean/` is missing from the imported environment, or if the audit encounters an additional axiom. It prints a deterministic digest of the Lean sources, the audit script, the toolchain and Lake configuration, and `verify.py`. The recorded digest is `52548b0f0045e1c6805a77d135ecf7ad58bb9210de2cf2df0711e0fde53a5bd0`.

For individual checks run

```sh
lake build RConjecture
lake env lean Audit.lean
lake env leanchecker -v --fresh RConjecture
```

The audit prints the full types of the 24 principal statements listed in [Audit.lean](../Audit.lean) and checks that their types contain no project constants. It collects the axioms of every declaration in the 465 modules, including private declarations and generated helpers. The fresh replay loads the full transitive dependency closure of the single root `RConjecture`.

## Lean4Lean

Use a disposable directory. The preparation program checks the hash of the upstream driver, pins its Lean and Batteries versions and adds a new entry point to enumerate the project declarations. It preserves the [Lean4Lean kernel](https://github.com/digama0/lean4lean/tree/9e068dc21e6bebb8642e00c91305d03794355c46).

```sh
work="$(mktemp -d)"
git clone https://github.com/digama0/lean4lean.git "$work/lean4lean"
git -C "$work/lean4lean" checkout --detach 9e068dc21e6bebb8642e00c91305d03794355c46
python3 verification/prepare_replay.py "$work/lean4lean"
(cd "$work/lean4lean" && lake build project_replay)
python3 verification/lean4lean.py "$work/lean4lean/.lake/build/bin/project_replay"
```

## External proof export

The [exporter](https://github.com/leanprover/lean4export/tree/cb4cd708e90f35252735c662bc97b55980d780a4) uses the project toolchain. The external readers in this run came from the [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0). The macOS arm64 ZIP was checked against the release SHA-256 `35ea8a8eba3d014feb16414610454322f6aad7679f8f0d9f09fb63754bb16e39` before extracting the three binaries.

Use the directory containing `nanoda_bin`, `con-ron` and `con-leche` as `readers`. The generated export requires approximately 515 MiB plus logs.

```sh
work="$(mktemp -d)"
git clone https://github.com/leanprover/lean4export.git "$work/export"
git -C "$work/export" checkout --detach cb4cd708e90f35252735c662bc97b55980d780a4
(cd "$work/export" && lake build lean4export)
readers="/path/to/lean-4.36.0/bin"
python3 verification/external.py --exporter "$work/export/.lake/build/bin/lean4export" \
  --bin-dir "$readers" --out "$work/checked"
```

[Roots.lean](Roots.lean) selects all public theorem declarations of the project. [external.py](external.py) checks the output format and Lean commit, decodes the name table, requires exactly one proof record per requested name, then runs all three external readers. The [recorded run](external.txt) summarizes the result.
