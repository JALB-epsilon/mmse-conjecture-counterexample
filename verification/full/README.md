# Combined verification

The [manuscript guide](../RESULTS.md) relates the numbered results to their formal statements. The [original conjecture](../translation/PublishedQuestion.lean) and the [decision problem](../translation/SourceClaim.lean) can be read separately from the proof.

## Proof modules

| Group | Count | Content |
|---|---:|---|
| [Library](../../lean/) | 465 | Counterexamples, identification results, asymptotics, entropy and sampling |
| [Supplemental checks](../README.md#statement-checks) | 6 | Alternative statements, one fixed pair for every smoothing variance, Gaussian extremality and residue estimates |
| [Translation](../translation/README.md) | 5 | Conditional expectation, minimum risk and the two disproofs using the same construction |
| [Further proofs](#further-proofs) | 7 | Minimum risk, high moments, residue asymptotics and the analytic estimates in Lemmas 11, 12 and 14 |

The total is **483 modules**. The generated import root, audit commands and export program are verification tools. The library has 465 modules with or without these additional checks.

## Further proofs

[DensityMinimum.lean](DensityMinimum.lean#L140) derives the least risk over all Borel estimators by completing the square in the Gaussian integral. It imports Mathlib alone. [DensityVerdict.lean](DensityVerdict.lean#L13) applies this identity to the same underlying analytic construction. A half-line separates the second law from each translate of either sign of the first. The [dependency trace](evidence/dependencies.txt) records the shared construction and the [check](ProofGraph.lean) excludes dependence of this proof on the other minimum-risk theorems.

[GroupTails.lean](GroupTails.lean#L337) fixes one pair of centered unit-variance inputs and the Gaussian variables before quantifying over the signal and smoothing levels. At scale $L$ each input gains a group of mass at least $e^{-2000L}$ at distance at least $2e^{L/4}$. Such groups eventually lie outside any fixed finite set, with a contribution bounded away from zero. Thus every absolute moment of real order $p\ge 8000$ is infinite. This sufficient bound holds for both inputs and all their smoothings with $0<t<1$.

[ResidueWindow.lean](ResidueWindow.lean#L241) gives exponential rate $-5/8$ for the integral of the magnitude on $[N,N+1]$. The full complex integral has magnitude of rate $-1$. The quotient therefore has rate $3/8$. [ExactResidue.lean](ExactResidue.lean#L50) gives the normalized limit $4\pi^3(1-i)$ uniformly for $|\operatorname{Re}\zeta-N^2/\pi|\le 250000$ and $|\operatorname{Im}\zeta|\le 250000$.

[PacketBounds.lean](PacketBounds.lean#L185) splits the logarithmic signal coordinate at $\pm 2\log N$. The exponential decay in the two tails absorbs the required powers. The middle interval costs a polynomial in $N$. For $|\operatorname{Im}\zeta|\le 250000$ the resulting estimate for large $N$ is

$$
|t_N(\zeta)|\le
2N^{600000}e^{-N}\exp\!\left(-\frac{\pi |\operatorname{Re}\zeta|}{N+24\log N}\right).
$$

The weighted norm is at most $2N^{600024}$. The same file proves the [residual bound](PacketBounds.lean#L227) and [nonvanishing of the normalized difference on compact sets](PacketBounds.lean#L251).

[LocalContour.lean](LocalContour.lean#L231) uses evenness in a neighborhood of $(0,0)$. The values of the successive primitives at zero depend only on the function near that point. The proof propagates a bound on those primitives through the connected open set. It quantifies over the expansion order before choosing how small the radius must be. The conclusion holds for all sufficiently small nonzero complex parameters.

## Checks and coverage

The [kernel replay](evidence/kernel.txt) passed on all 483 modules. [Lean4Lean](evidence/lean4lean.txt) checked all 6,654 safe project declarations. The [dependency audit](evidence/trust.txt) and [export inventory](evidence/coverage.json) agree on the counts below.

| Group | modules | all safe declarations | all theorem declarations | public theorem names |
|---|---:|---:|---:|---:|
| Library | 465 | 6,391 | 5,011 | 3,514 |
| Six supplements | 6 | 84 | 74 | 16 |
| Translation | 5 | 16 | 9 | 9 |
| Additional arguments | 7 | 163 | 143 | 67 |
| Combined | 483 | 6,654 | 5,237 | 3,606 |

The combined set of 3,606 public theorem names consists of [3,514 from the library](../theorems.txt) and [92 from the supplements](evidence/additional-public.txt). The [export record](evidence/readers.txt) includes the SHA-256 digest of the complete export. [Nanoda](evidence/nanoda_bin.txt), [con-ron](evidence/con-ron.txt) and [con-leche](evidence/con-leche.txt) accepted it.

The checks overlap. The Lean kernel rechecks the imports in a fresh environment. Lean4Lean is a second implementation of the type checker. Nanoda, con-ron and con-leche read an exported proof representation. The latter two share a design. The [library-only export](../coverage.json) starts at all public theorem names. The [combined export](evidence/coverage.json) starts at every safe declaration, including private lemmas and generated proof terms. [The inventory comparison](inventory.py) preserves the distinction between numeric and string name components.

The [audit](AuditAll.lean) names the four compiler-generated runtime helpers, checks each module's safe declaration count against Lean4Lean, and walks the dependencies of every safe local declaration. It rejects any unsafe or partial dependency. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [manifest](SHA256SUMS) covers the proof supplements, tools and records in this directory. [The consistency checker](../check.py) recomputes the source digest and compares the archived records.

## Reproduction

Start from the repository root with Python 3.9 or later, Git and the pinned Lean toolchain. If the main library is already built, omit the first command.

```sh
python3 verify.py --cache
work="$(mktemp -d)"
python3 verification/full/verify_all.py --out "$work/full"
LEAN_PATH="$work/full" lake env lean -DwarningAsError=true verification/full/ProofGraph.lean
```

To replay with Lean4Lean and check the export, use the three [reader binaries](../README.md#external-proof-export) in a directory named by the shell variable `readers`. The following commands keep the same working directory and use the build above.

```sh
git clone https://github.com/digama0/lean4lean.git "$work/lean4lean"
git -C "$work/lean4lean" checkout --detach 9e068dc21e6bebb8642e00c91305d03794355c46
python3 verification/prepare_replay.py "$work/lean4lean"
(cd "$work/lean4lean" && lake build project_replay)
git clone https://github.com/leanprover/lean4export.git "$work/export"
git -C "$work/export" checkout --detach cb4cd708e90f35252735c662bc97b55980d780a4
python3 verification/full/check_readers.py \
  --build "$work/full" --out "$work/checked" \
  --lean4lean "$work/lean4lean/.lake/build/bin/project_replay" \
  --exporter-src "$work/export" --bin-dir "$readers"
```

[The export driver](AllSafeExport.lean) uses the pinned [lean4export module](https://github.com/leanprover/lean4export/blob/cb4cd708e90f35252735c662bc97b55980d780a4/Export.lean) and selects the roots directly from the environment. The verifier checks the module hash before compiling it. The complete export and inventory remain in the requested output directory. The repository includes the coverage summary and the reader logs.
