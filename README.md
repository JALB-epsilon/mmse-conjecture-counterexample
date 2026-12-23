# A counterexample to the MMSE conjecture

**Jose Antonio Lara Benitez**

**Second version (current):** [article](journal/paper/mmse-conjecture.pdf) · [LaTeX sources](journal/paper/) · [Lean files for this version](journal/lean/) · [guide and changes](journal/README.md) · [arXiv source](journal/paper/mmse-conjecture-arxiv.zip)

**DOI of the paper:** [10.48550/arXiv.2612.27963](https://doi.org/10.48550/arXiv.2612.27963), which always leads to the newest version

**First version:** [manuscript](paper/mmse-conjecture.pdf) · [LaTeX sources](paper/) · [Paper to Lean](verification/RESULTS.md) · [arXiv source](paper/mmse-conjecture-arxiv.zip)

**Lean library:** [sources](lean/) · [Conjecture](verification/translation/PublishedQuestion.lean) · [Disproof](verification/translation/PublishedVerdict.lean) · [Counterexamples](lean/UCounterexample.lean) · [Verification](verification/README.md) · [History](HISTORY.md)

The release [manuscript-2026-12-23-r6](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-23-r6) contains version 2 of [arXiv:2612.27963](https://arxiv.org/abs/2612.27963). Every numbered statement of that version has a formal proof, and the links in its margin lead to this release. The Lean library, the first manuscript and their verification records are unchanged from [manuscript-2026-12-16-r5](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r5), which is arXiv version 1. The description below follows the numbering of the first version. The [guide](journal/README.md#correspondence-of-numbered-results) compares the two.

Let $Z$ be standard Gaussian noise independent of a real input $X$. The function

$$M_X(s)=\mathbb E[(X-\mathbb E[X\mid \sqrt{s}X+Z])^2]$$

is the minimum mean-square error at signal-to-noise ratio $s$. [Guo, Wu, Shamai and Verdú, Conjecture 1](https://arxiv.org/pdf/1004.3332#page=19) states that the whole curve determines a centered law up to reflection.

**The conjecture is false.** Two centered, unit-variance laws can agree for every $s\ge 0$ and remain distinct up to reflection. One construction uses countably many atoms. Gaussian smoothing of this fixed pair gives strictly positive densities with entire extensions in any total variation neighborhood of the standard Gaussian. [The same examples](verification/full/GroupTails.lean#L337) have infinite absolute moments of every real order $p\ge 8000$. Identification for inputs with all moments finite remains open in this work.

**Formal verification.** The [Lean 4 disproof](verification/translation/PublishedVerdict.lean) starts from the [Gaussian channel and conditional expectation](verification/translation/PublishedQuestion.lean). Five proof checkers verified the formalization. The [Lean kernel](verification/full/evidence/kernel.txt) replayed 483 modules. [Lean4Lean](verification/full/evidence/readers.txt) checked all 6,654 safe project declarations. Nanoda, con-ron and con-leche checked the same export, including 3,606 public theorem names and their dependencies. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](verification/README.md) gives the scope of each check.

**Finite inputs.** [Akihiro Koide](https://doi.org/10.6084/m9.figshare.34909623.v3) and [Elias Badalov](https://doi.org/10.6084/m9.figshare.35184259.v1) proved identification for two finite laws, and for equality at all large signal levels a [second theorem of Badalov](https://doi.org/10.6084/m9.figshare.35204437.v1) extends this to a compactly supported competitor. The proof here is different and formally verified in Lean, and it needs less: any infinite subset of the positive signal-to-noise ratios determines a finite law up to translation and reflection among all compactly supported competitors. For two arbitrary bounded inputs, agreement to every order along one positive sequence tending to zero determines the entire curve. Whether equality of the curve identifies every compactly supported input remains open here.

**Entropy and finite samples.** The counterexamples have equal entropy at every positive time along Gaussian heat flow. Infinitely many heat times identify a finite reference among compactly supported laws. For laws on at most three sites, nine is the sharp almost-everywhere sampling threshold. The appendix gives explicit rational certificates for the three-site results.

**Origin of the construction.** In 1995 [Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027) asked whether the first absolute moments of all partial sums characterize the Gaussian law without assuming symmetry. My [counterexample to that characterization](https://arxiv.org/abs/2612.20988) suggested the key idea for Theorem 1. Both constructions cancel errors across scales while preserving positive atom masses. [Section 1.4](paper/01_introduction.tex#L230-L291) and the [comparison below](#connection-to-the-gaussian-counterexample) explain how I adapted the idea to MMSE.

## Finite laws and earlier results

[Koide](https://doi.org/10.6084/m9.figshare.34909623.v3) proved identification from the right derivatives at zero, a uniform bound on the necessary order and the $4N-3$ almost-everywhere sample bound. Proposition 18 checks the pair from his Proposition 12.2 with rational certificates. The pair first differs at order eight. Theorem 17 addresses a different count, the number of positive signal levels. Every seven-tuple fails for some pair of three-site laws. An open set of eight-tuples fails, and almost every nine-tuple succeeds for all such laws.

[Badalov](https://doi.org/10.6084/m9.figshare.35184259.v1) obtained finite identification from the low-signal expansion and from equality at all sufficiently large signal levels. He treated [uniform arithmetic progressions against bounded competitors](https://doi.org/10.6084/m9.figshare.35201416.v1) and [two-point laws and uniform progressions against square-integrable competitors](https://doi.org/10.6084/m9.figshare.35204437.v1). His spacing theorem also reduces a compact competitor to finite support under equality on a whole high-signal tail. Theorem 2 allows an arbitrary infinite set of positive signal levels.

[Kazufumi Yamana, Theorem 1.1(b)](https://doi.org/10.5281/zenodo.24962788) proves that the full MMSE curve on $s>0$ identifies a Poisson, gamma or negative binomial law up to translation and reflection among laws with all moments finite. Both members of each pair in Theorem 1 have infinite absolute moment of order $8000$.

## Reading the proofs

The [manuscript](paper/mmse-conjecture.pdf) and [arXiv ZIP](paper/mmse-conjecture-arxiv.zip) use the same [LaTeX files](paper/). Section 15 identifies the 483 Lean source files by their [SHA-256 digest](verification/full/evidence/kernel.txt), which begins with `c24b7cdc89dab874`. The [verification history](HISTORY.md#source-and-archive-identity) gives the complete digests of the sources and the ZIP.

The [guide to the 19 numbered results](verification/RESULTS.md) links each theorem, corollary, proposition and lemma to its formal argument and records differences in the intermediate bounds and hypotheses. The [statement guide](verification/translation/README.md) compares the published conjecture with two Lean formulations. The [first](verification/translation/PublishedQuestion.lean) uses conditional expectation in separate Gaussian channels. The [second](verification/translation/SourceClaim.lean) minimizes the loss over all Borel estimators. Both formulations use the same counterexample. The [direct disproof](verification/translation/PublishedVerdict.lean) invokes only the countable witness theorem from the library.

A [second calculation of the minimum](verification/full/DensityMinimum.lean#L140) completes the square for each observation. The [corresponding disproof](verification/full/DensityVerdict.lean#L13) uses the same analytic construction. The [dependency trace](verification/full/evidence/dependencies.txt) records which parts of the proof the different formulations share.

The [root module](lean/RConjecture.lean) and its dependencies comprise 465 project modules. Lean audited 6,395 project declarations, with only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The independent Lean4Lean run checked 6,391 declarations. It skips four compiler-generated runtime helpers. The export contains all 3,514 public theorem names and their dependencies.

The 24 principal statements in [Audit.lean](Audit.lean) use only Lean's Init library and Mathlib in their types. The printed statements in the [build record](verification/clean-build.txt) expose the conditional expectations, measures, quantifiers and limits. The Lean namespace is `MMSE`.

| Result | Principal declarations | Source |
|---|---|---|
| Conjecture on a single probability space | `Audit.disproof` | [Question](lean/RQuestion.lean) · [Proof](lean/RConjecture.lean) |
| Common noise and attained minimum error | `Audit.common_noise_counterexample` | [RCommon](lean/RCommon.lean) · [RDecision](lean/RDecision.lean) |
| Original question restricted to standardized laws | `conjecture_one_false` | [NNegation](lean/NNegation.lean) |
| Countable, analytic and local counterexamples | `countable_counterexample`, `analytic_counterexample`, `local_counterexample` | [UCounterexample](lean/UCounterexample.lean) |
| Same pairs with equal heat-flow entropy | `countable_counterexample_entropy`, `analytic_counterexample_entropy` | [NHeatFailure](lean/NHeatFailure.lean) |
| Finite reference and compact or finite Gaussian mixture competitor | `finite_reference` | [NConjecture](lean/NConjecture.lean) |
| Any infinite positive schedule and flat agreement at zero | `finite_compact_iff` | [NPublic](lean/NPublic.lean) |
| Flat agreement or bounded infinite samples determine the curve | `bounded_transfer` | [NClass](lean/NClass.lean) |
| Minimum component variance and mass, recovery for equal variances | `gaussian_mixture_recovery` | [NMixturePublic](lean/NMixturePublic.lean) |
| Heat-flow entropy difference and finite identification | `entropy_area`, `finite_compact_entropy` | [NHeatPublic](lean/NHeatPublic.lean) |
| Finite identification and asymptotic discrepancy at both ends | `infinite_samples`, `finite_two_limits` | [HFinite](lean/HFinite.lean) |
| Uniform order at zero | `bounded_power` | [HUniform](lean/HUniform.lean) |
| Simultaneous and fixed-reference designs | `generic_design`, `fixed_design` | [SSSamples](lean/SSSamples.lean) |
| Three-site sharp almost-everywhere count and open family of ambiguous eight-tuples | `three_site_generic_channel`, `three_site_bad_eight_example` | [AXNine](lean/AXNine.lean) |
| Every seven-tuple fails for some pair | `three_site_sample_example` | [ASeven](lean/ASeven.lean) |
| Standardized pair with first unequal coefficient at order eight and rescaling of ambiguous designs | `Audit.normalized_three_site_example`, `Audit.rescale_ambiguous` | [RThree](lean/RThree.lean) |
| Risk formula on arbitrary probability spaces | `posterior_integral` | [MCanonical](lean/MCanonical.lean) |

The [question](lean/RQuestion.lean) imports only Mathlib. A characterization for all centered inputs would apply to square-integrable inputs of variance one. The [witness](lean/RCommon.lean) fixes both inputs and one Gaussian noise variable independent of the pair before quantifying over the signal level. It proves equality of attained minimum errors and excludes both distributional conclusions. The [statement audit](verification/ADVERSARIAL.md) explains the checks of the quantifiers, conditioning and integrability.

### Counterexample

Multiplying the risk by the signal-to-noise ratio turns spatial dilation into translation of a profile in the logarithm of that ratio. A [sector estimate](lean/UDRisk.lean) controls the interaction of distant groups. [Moment cancellation](lean/UEVariation.lean) controls the low-signal tail. A rare central atom supplies a profile with a [uniformly nonzero transform](lean/UBLower.lean) at frequencies selected by its mass. The [residue asymptotic](lean/UMAsymptotic.lean) is the key lower bound.

[Local inversion](lean/UTInverse.lean), [quadrature](lean/UQuadrature.lean) and [finite approximation](lean/UJApprox.lean) give translates that cancel a prescribed difference of profiles. The [correction step](lean/UGStep.lean) adds a small group to each law. The [iteration](lean/UGIteration.lean) preserves the discrepancy of the largest atom masses and makes the profile error tend to zero. [Passage to the limit](lean/ULSequence.lean), [centering and scaling](lean/UNormalized.lean) and [continuity at zero](lean/UContinuity.lean) give the standardized laws. Adding independent [Gaussian noise](lean/VHIdentity.lean) preserves equality and yields the [total variation estimate](lean/VTLower.lean).

### Finite identification

The low-signal argument turns flat agreement into a [contour identity](lean/ZPContour.lean). A [circle](lean/ZGCircle.lean) enclosing a selected zero permits continuation to negative values of the parameter. The [pole test](lean/ZCPole.lean) recovers the extreme sites. [Distinct pole orders](lean/ZEqual.lean) prevent a cancellation when two rates coincide. The [high-signal expansion](lean/HFinite.lean) excludes infinitely many crossings escaping to infinity.

For bounded laws, a [maximum principle](lean/NFMaximum.lean) and a [truncation argument](lean/NFIdentity.lean) give equality of the full curves. [Compactness and separation](lean/NCompact.lean) reduce a compact competitor of a finite law to the finite case. For [mixtures](lean/NRMixture.lean), removing a common Gaussian component brings the smallest variance to zero. The weight of the remaining atoms is visible in the high-signal limit. The [integral I–MMSE formula](lean/VEEquality.lean) transfers the negative and positive results to heat-flow entropy.

Almost every positive $q$-tuple identifies all laws on at most three sites exactly when $q\ge 9$. An open family of eight-tuples fails. Whether some particular eight-tuple identifies every law in the class remains open here.

## Connection to the Gaussian counterexample

In my [earlier paper](https://arxiv.org/abs/2612.20988), a purely atomic input reproduces the first absolute moment of every Gaussian partial sum. The construction needed corrections of both signs while keeping every atom mass positive. At opposite frequencies, the characteristic function takes conjugate values $e^{-\lambda\pm i\theta}$. Averaging their $n$th powers gives $e^{-n\lambda}\cos(n\theta)$. The cosine supplies the sign. Scaling both parameters translates this profile in $\log n$.

I used the same strategy for the MMSE difference. A group of law $A$ in one input and a group of law $C$ in the other, each of mass $w>0$, contribute $w(F_A-F_C)$ when their risks are computed separately. Exchanging the groups reverses the sign. Scaling the atoms translates the correction in $\log s$. The proof bounds the error from interactions between groups at every signal level.

For MMSE, the Gaussian itself is identifiable at **one positive SNR**. For a centered input of variance one and $s>0$, [Guo et al., Proposition 15](https://arxiv.org/pdf/1004.3332#page=13) gives

$$M_X(s)\le \frac{1}{1+s},\qquad M_X(s)=\frac{1}{1+s}\ \Longleftrightarrow\ X\sim N(0,1).$$

At zero every such input has MMSE one. At positive SNR, the equality case forces both members of the counterexample to be non-Gaussian.

| | Absolute moments of partial sums | MMSE in Gaussian noise |
|---|---|---|
| Observations | Every positive integer sample size | Every real signal-to-noise ratio $s\ge 0$ |
| Scale | Geometric scales give a periodic function of log sample size | Dilation translates a profile along the whole log SNR line |
| Cancellation | Conjugate complex rates cancel nonconstant Fourier modes | Translated profiles approximate the negative of the current discrepancy |
| Positivity | A common law on the $5$-adic units coordinates phases. Bounds in each residue class protect its mass. | Swapping the two groups of atoms reverses a correction. Both laws gain positive mass. |

For $F_X(x)=e^x M_X(e^x)$ the [scaling identity](lean/UScale.lean) gives

$$F_{aX}(x)=F_X(x+2\log a),\qquad a>0.$$

The MMSE of a mixture depends nonlinearly on its components. The proof bounds the [interaction between groups](lean/UDRisk.lean) and uses a [rare central atom](lean/UMAsymptotic.lean) to obtain the Fourier lower bounds needed for [local inversion](lean/UTInverse.lean). The [successive corrections](lean/UGIteration.lean) drive the discrepancy to zero while preserving a difference in the largest atom masses.

The MMSE formalization imports only this project's modules and Mathlib. [NOTICE](NOTICE) records the verification tools adapted from the [Gaussian repository](https://github.com/JALB-epsilon/bms-gaussian-counterexample/tree/4c8149c4e0dba3d13af1f0c624f595b44a06b40b).

## Reproduction

Use Python 3.9 or later, Git and [elan](https://github.com/leanprover/elan). Run these commands from the repository root.

```sh
python3 verification/check.py
python3 verification/three-atoms-check.py
python3 verify.py --cache
python3 verification/statements.py --replay
```

The first command checks the submission archive, the links in Section 15 and the proof source hashes against the archived audit and replay records. It also checks that the formal boxes for the three-site examples lie inside the rational boxes in the manuscript. The second checks the two rational certificates in the appendix using Python's standard library. The third command builds Lean, audits the project declarations and runs a fresh kernel replay. A populated Mathlib cache permits omitting `--cache`. The last command compiles six supplemental Lean files, checks their axiom reports and replays the library together with these files in a fresh kernel.

To replay the two formulations of the original conjecture, run `python3 verification/translation/verify_translation.py . --fresh` after the library build. The [statement guide](verification/translation/README.md#reproduction) also gives the command for four negative controls.

The [combined replay](verification/full/README.md) covers **483 proof modules**. These comprise the 465 library modules, six supplements, five modules for the two formulations of the conjecture, and seven more files covering high moments, analytic estimates and a second calculation of minimum risk. A separate export includes every safe declaration, including private lemmas and generated proofs.

The [verification guide](verification/README.md) describes Lean4Lean and the separate checks of the public-theorem export with Nanoda, con-ron and con-leche. The [notice](NOTICE) records reuse.

The [independent restatement](verification/Restatement.lean) gives a counterexample on one probability space. The [forward implication](verification/Direct.lean) uses nonnegative SNRs and the original order of the laws. The [estimator formulation](verification/AllDecoders.lean) takes the minimum over every Borel decoder, including decoders of infinite risk. [Theorem 1](verification/TheoremOne.lean) fixes one countably carried pair before quantifying over the smoothing parameter. The same file verifies the rescaling of ambiguous tuples with conditional expectations.

Two further checks cover the [Gaussian equality case at one positive SNR](verification/GaussianExtremality.lean) in Section 1.4 and the [pointwise and integrated residue estimates](verification/ResidueCheck.lean) in Section 5.3. All six files use the library and are separate from the 465 project modules.

## Manuscript files

The [master file](paper/mmse-conjecture.tex) loads twenty numbered files, from the [abstract](paper/00_abstract.tex) through the [references](paper/19_references.tex). To build the paper from the repository, run

```sh
cd paper
latexmk -pdf mmse-conjecture.tex
```

The [arXiv archive](paper/mmse-conjecture-arxiv.zip) contains these same 21 files at the top level. The bibliography is included. The repository PDF was compiled with pdfLaTeX from the extracted archive.

To check the advertised revision in a clean clone, run the following command from the repository root.

```sh
python3 verification/release.py --zip paper/mmse-conjecture-arxiv.zip
```

This compares local and GitHub main with the annotated tag in [CITATION.cff](CITATION.cff), checks the manuscript files against the ZIP and verifies the recorded digests. Replace the ZIP path to check a separate copy. Use `--local` for an offline comparison of the local refs and files.

## Citation

[CITATION.cff](CITATION.cff) gives the software citation for the Lean formalization and verification tools. The [manuscript](paper/mmse-conjecture.pdf) cites the [earlier Gaussian paper](https://arxiv.org/abs/2612.20988) and the [original question](https://doi.org/10.1137/1140027) in Section 1.4 and references [6] and [7].

## License

The Lean and Python files are licensed under the [Apache License, Version 2.0](LICENSE). The license excludes the paper and its source.

## AI assistance

I used large language models extensively throughout this work. Their help made it possible for me to turn the idea from my Gaussian counterexample into a proof of Theorem 1. The tools used for the second version are listed in its declarations. For the first version I used OpenAI’s Astra, OpenAI Codex and Anthropic’s Claude Fable to develop and check the mathematics. I relied heavily on Codex to formalize proofs in Lean, write verification scripts, and draft and revise the paper. Claude Fable 5.2 rebuilt the original Lean library from source and supplied a separate formal statement of the negation of the conjecture. I take full responsibility for the results and their presentation. See the [acknowledgments](paper/17_acknowledgments.tex) and [statement on AI use](paper/18_ai_use.tex) on page 30.
