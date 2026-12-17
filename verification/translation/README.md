# Conjecture 1 in Lean

[Guo, Wu, Shamai and Verdú, Conjecture 1, page 19](https://arxiv.org/pdf/1004.3332#page=19) asks whether the full MMSE curve determines a centered real law up to reflection. The answer is negative. A fixed pair of centered laws with variance one has equal MMSE at every real signal-to-noise ratio $s\ge 0$. The laws differ even after reflection.

## Conditional expectation

Read [PublishedQuestion.lean](PublishedQuestion.lean) alongside [equations (3)–(5), page 2](https://arxiv.org/pdf/1004.3332#page=2). The file imports only Mathlib. It states both directions of the conjecture. [PublishedVerdict.lean](PublishedVerdict.lean) refutes the forward direction and proves

```lean
theorem published_conjecture_false : ¬ PublishedQuestion.ConjectureOne
```

The proof invokes one result from the library, [MMSE.countable_counterexample](../../lean/UCounterexample.lean#L14). It realizes each law on its product with the standard Gaussian law.

| Condition | Formal statement |
|---|---|
| Centered inputs | Each input is a measurable, integrable real random variable of mean zero. The two probability spaces may differ. |
| Noise | Each noise has law `gaussianReal 0 1` and is independent of its input. |
| Observation | The sigma algebra for conditioning is the inverse image of the Borel sigma algebra under $\omega\mapsto\sqrt{s}\,X(\omega)+N(\omega)$. |
| Error | The nonnegative integral of the squared conditional-mean residual allows infinite loss. The witness theorem proves integrability of both losses. |
| Quantifiers | The witnesses are fixed before quantifying over all real $s\ge 0$. The common loss is one at zero and strictly positive and finite at each finite SNR. |
| Conclusion | The first Borel law must equal the second or its image under $x\mapsto -x$. The witnesses exclude both equalities. |

The [library statement](../../lean/RQuestion.lean) restricts the question to square-integrable variables on a common probability space with one noise independent of the pair. Its [disproof](../../lean/RConjecture.lean) also suffices since the proposed identification would hold on that subclass.

## Minimum over estimators

[SourceClaim.lean](SourceClaim.lean) formulates the problem directly for laws, again using only Mathlib. For an input law $\mu$ and the standard normal law $\gamma$, the risk is

$$
\inf_{g:\mathbb R\to\mathbb R\ \mathrm{Borel}}
\int_{\mathbb R^2}(x-g(\sqrt{s}\,x+z))^2\,d(\mu\otimes\gamma)(x,z).
$$

[DecisionTest.lean](DecisionTest.lean) proves that for each square-integrable input the infimum is attained and equals the conditional-expectation loss in every realization with independent standard Gaussian noise. The infimum includes estimators of infinite risk. The theorem `fixed_pair` gives the same obstruction to identification for this definition. Both proofs use the same underlying construction.

[CenteredCheck.lean](CenteredCheck.lean) verifies equality in separate channels for every realization of the witness laws. Centering removes translations because $Y\overset{d}=b+\eta X$ with $\eta\in\{-1,1\}$ implies $0=\mathbb E Y=b+\eta\mathbb E X=b$. The witnesses exclude every translation and either sign. For a centered finite reference and a centered compactly supported competitor, the theorem `finite_reference` proves that agreement on any infinite set of positive SNRs is equivalent to equality up to reflection.

## Verification

[TranslationAudit.lean](TranslationAudit.lean) prints the definitions, principal statements and axiom lists. [DependencyCheck.lean](DependencyCheck.lean) traces the constants used in the questions and the proofs. The [kernel record](evidence/checks.txt) includes the five individual module replays and a fresh replay of the direct disproof with its imports. The nine theorems use only `propext`, `Classical.choice` and `Quot.sound`. The two questions depend on zero MMSE modules. [Lean4Lean](evidence/lean4lean.txt) checked all 16 declarations from an empty environment, processing 55,688 declarations including dependencies.

The [negative controls](evidence/controls.txt) change the noise variance, observation, input class and conclusion separately. Each altered statement compiled. Lean rejected the unchanged proof in all four cases. These tests check the sensitivity of this proof to the statement. The correspondence between the formal definitions and the published question remains a mathematical judgment.

## Reproduction

Run the following commands from the repository root. Skip the first command if the [library build](../README.md#clean-check) is complete.

```sh
python3 verify.py --cache
python3 verification/translation/verify_translation.py . --fresh
python3 verification/translation/negative_controls.py .
```

For [Lean4Lean](../README.md#lean4lean), pass `--lean4lean /absolute/path/to/project_replay` to `verify_translation.py`. The [manifest](SHA256SUMS) records the files in this directory. The repository check `python3 verification/check.py` validates those hashes and the archived results. These additional checks are separate from the 465 library modules and the six [supplemental checks](../README.md#statement-checks).
