# A counterexample to the MMSE conjecture: second version

This is the second version of the article, with the Lean proofs written for it. The first version is [arXiv:2612.27963v1](https://arxiv.org/abs/2612.27963v1), identical to the release [manuscript-2026-12-16-r5](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r5). The main theorems are the same. The exposition is new, and every numbered statement has a formal proof in Lean 4.

In the release `manuscript-2026-12-23-r6`, to which the links in the article lead, this folder is called `journal/`. The article and the Lean files are the same.

## Files

| Path | Content |
|---|---|
| `paper/` | Main file with title, author and the list of sections, and the PDF |
| `paper/preamble.tex` | Packages, theorem environments, notation and figure styles |
| `paper/lean_links.tex` | Targets of the links to the Lean declarations: file, line and name in the release `manuscript-2026-12-23-r6` |
| `paper/sections/00_abstract.tex` | Abstract |
| `paper/sections/01_…` to `12_…` | Sections 1 to 12. The file number is the section number |
| `paper/sections/13_declarations.tex`, `14_references.tex` | Statements and references |
| `paper/figures/01_…` to `16_…` | Figures 1 to 16. The file number is the figure number |
| `lean/` | Lean proofs written for this version |
| `verification/` | Records of the five proof checkers for these files |

## Changes from the first version

- The problem is posed as recovery of a measure from the entropy of its heat evolution. The MMSE formulation follows from the I–MMSE identity.
- The introduction explains the intuition of two waves that cancel and has separate outlines of the construction and of the identification argument.
- The proofs are written out in more detail and divided into lemmas. The iteration has its own proposition.
- Sixteen figures illustrate the conjecture and the counterexample, the cases that are settled, the cancellation of waves and the steps of both proofs.
- The introduction states what is new in Theorem 1.3 and compares its proof with the earlier ones of Koide and Badalov (Section 1.5). For equality at all large signal-to-noise ratios the theorem also follows from two results of Badalov.
- Constants, error terms and hypotheses are those of the Lean proofs.
- Real analyticity of the MMSE is attributed to Guo, Wu, Shamai and Verdú under the conditions of their Proposition 8.
- The remark on higher dimensions is new.
- The finite sampling theorem and the three-site appendix are omitted. The text refers to arXiv v1 for them.

## Correspondence of numbered results

| Second version | First version |
|---|---|
| Theorem 1.2 (counterexample) | Theorem 1 |
| Theorem 1.3 (finite reference) | Theorem 2 |
| Theorem 1.4 (transfer from zero) | Theorem 3 |
| Theorem 1.5 (Gaussian mixtures) | Theorem 4 |
| Theorem 1.6 (both ends) | Theorem 6, without the uniform order (Remark 8.3) |
| Corollary 1.7 (entropy) | Corollary 5 |
| Omitted | Theorems 7 and 17, Proposition 18 |

## Lean

Every theorem, proposition, lemma, corollary and remark of the article has a formal counterpart, listed in Section 12 with links. The files in `lean/` contain the statements that the first release does not have in this form. They import that release without changing it.

| File | Statements |
|---|---|
| `JournalRisk.lean` | Lemma 2.1(i)–(iii), Remark 2.5 |
| `JournalBridge.lean` | Formula (2.2), Lemma 2.1(iv) |
| `JournalShift.lean` | Lemma 2.6 |
| `JournalSteps.lean` | Proposition 3.2, Lemma 5.2, hypothesis of Remark 10.2 |
| `JournalStep.lean` | Proposition 3.3 |
| `JournalNoise.lean`, `JournalDimension.lean`, `JournalEntropy.lean` | Remark 3.5 |
| `JournalParts.lean` | Lemmas 4.3, 6.3 and 6.4, Proposition 9.3 |
| `JournalFourier.lean` | Lemmas 4.1(ii), 5.1 and 6.1 |
| `JournalPrimitive.lean` | Lemma 7.1 |
| `JournalMixture.lean` | Lemma 10.1 for Gaussian mixtures |
| `JournalCircle.lean` | Lemma 8.1 |
| `JournalTransfer.lean` | Theorem 1.4 for every s ≥ 0, Remark 10.2 for bounded sets of samples |
| `JournalSlow.lean` | Lemma 10.3 |
| `LocalContour.lean` | Unchanged copy of `verification/full/LocalContour.lean`, imported by `JournalPrimitive.lean` |

```sh
cd lean && lake exe cache get && lake build
```

Checked on 2026-12-23 with Lean v4.29.0-rc3, all without errors:

- All 465 library modules of the first release were rebuilt from source and replayed with `leanchecker --fresh`.
- The files in `lean/` were built with `lakefile.toml` and replayed with `leanchecker`. Lean4Lean, Nanoda, con-ron and con-leche also accepted them, with everything they depend on ([records](verification/README.md)).
- The supplements that the article links to (`verification/full/`) were compiled.
- The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the formal statements. That they say the same as the text was checked by reading, once by Claude Opus 5.6 and once separately by OpenAI's Astra.
