# Statement audit

[Guo, Wu, Shamai and Verdú](https://arxiv.org/pdf/1004.3332#page=19) state in Conjecture 1 that two centered real inputs have the same MMSE curve on the entire nonnegative real axis exactly when their laws agree up to reflection. [Equations (3)–(5)](https://arxiv.org/pdf/1004.3332#page=2) specify the channel and the squared-error criterion.

The [direct formulation](translation/PublishedQuestion.lean) allows integrable inputs on different probability spaces. The [statement guide](translation/README.md) compares it with the source and gives the separate verification records for both definitions of MMSE.

## Scope of the disproof

The [formal disproof](translation/PublishedVerdict.lean) refutes the forward implication for one fixed pair. [Theorem 1 with the moment bounds](full/GroupTails.lean#L337) proves that the witnesses and their Gaussian smoothings have infinite absolute moments of every real order $p\ge 8000$. In particular they have unbounded support.

[Koide](https://doi.org/10.6084/m9.figshare.34909623.v3) and [Badalov](https://doi.org/10.6084/m9.figshare.35184259.v1) proved identification for two finite laws. [Badalov's spacing theorem](https://doi.org/10.6084/m9.figshare.35204437.v1) treats equality throughout a high-signal tail. [Yamana, Theorem 1.1(b)](https://doi.org/10.5281/zenodo.24962788) assumes one of three reference laws and a competitor with moments of every order. The [proof guide](RESULTS.md) states the hypotheses verified here for each result.

## Logical implication

[The proposed characterization](../lean/RQuestion.lean) imports only Mathlib. It restricts the assertion to square-integrable inputs on a common probability space with noise independent of the pair. Any universal characterization in the original question applies to this subclass. [The disproof](../lean/RConjecture.lean) invokes the forward implication for the witnesses in [RCommon.lean](../lean/RCommon.lean). Equal curves would force one of the two excluded conclusions in distribution.

## Checks on the witnesses

| Point checked | Formal evidence |
|---|---|
| One fixed pair at all signal levels | The measure and coordinates in [the witness](../lean/RCommon.lean) precede the quantifier over all real $s\ge 0$. Both inputs have mean zero and variance one. |
| Noise law and independence | The third coordinate has law `gaussianReal 0 1`. It is independent of the ordered pair. Each observation uses the same noise and its own input. |
| Conditioning | [`direct_cond`](../lean/RDecision.lean) checks the observation sigma algebra, finiteness conditions, measurability and the conditional-expectation integral identity on every measurable event in that sigma algebra. |
| Squared error | Both squared losses are integrable. Their common expectation is positive, at most $1/(1+s)$, and equals one at zero. [`decoder_minimum`](../lean/RDecision.lean) proves that a measurable decoder attains the minimum. |
| Distributional conclusions | The two pushforward laws differ, as do one law and the reflection of the other. The [countable and analytic examples](../lean/UCounterexample.lean) exclude even translation followed by either sign. |
| Gaussian smoothing | The [smoothing identity](../lean/VHIdentity.lean) propagates equality. The [density and distance theorem](../lean/UCounterexample.lean) quantifies over every $0<t<1$ and gives the total variation estimate for $t\ge 1/2$. |

## Four further formulations

After building the library, run `python3 verification/statements.py --replay`. The [record](statements.txt) gives each checked name and its axioms. The four formulations below and the two analytic checks that follow import the library. They are separate from the project module count and theorem export.

1. [Restatement.lean](Restatement.lean) puts two inputs and a shared noise variable on one probability space and compares the conditional losses.
2. [Direct.lean](Direct.lean) negates the forward implication in the original order of the two laws. The signal level has type `ℝ≥0`. Conditioning uses the Borel sigma algebra explicitly.
3. [AllDecoders.lean](AllDecoders.lean) minimizes the nonnegative integral over **all** Borel estimators, allowing infinite loss. The two sets of attainable risks have the same strictly positive finite least element for each signal level. This formulation avoids conditional expectation in its conclusion.
4. [TheoremOne.lean](TheoremOne.lean) states Theorem 1 of the paper as printed. The two countably carried inputs, the Gaussian variable used for smoothing and the noise live on one probability space and are fixed before the smoothing parameter. The file also states the rescaling of ambiguous three-site tuples with conditional expectations.

## Direct calculation of the minimum

[DensityMinimum.lean](full/DensityMinimum.lean#L15) defines attainable risks as integrals of squared losses under the product of the input law and the standard Gaussian law. It proves the minimum formula by completing the square at each observation. [DensityVerdict.lean](full/DensityVerdict.lean#L13) uses the analytic construction to obtain the same minimum for two laws for every nonnegative signal level. For each translation and each sign a half-line separates the two laws. The [dependency check](full/ProofGraph.lean) verifies that this calculation of the minimum uses no library theorem and that the disproof shares the analytic construction.

## Analytic checks

[GaussianExtremality.lean](GaussianExtremality.lean) verifies the equality case of [Guo et al., Proposition 15](https://arxiv.org/pdf/1004.3332#page=13) used in Section 1.4. At any fixed positive signal level, two distinct centered laws of variance one with equal risks must both have risk strictly between zero and $1/(1+s)$. At zero every such law has risk one.

[ResidueCheck.lean](ResidueCheck.lean) uses the residue integrand in equation (5.2). It vanishes at zero. On the moving frequency rectangles of Section 5.3, the log magnitude divided by $N$ tends to $-5/8$ at $z=N$ and to $-1$ for the integral. For every $c<3/8$ and all sufficiently large $N$, the integral has positive magnitude and the point value exceeds it in magnitude by a factor greater than $\exp(cN)$.

[ResidueWindow.lean](full/ResidueWindow.lean#L241) establishes the rate $-5/8$ for the integral of the magnitude over $[N,N+1]$. The ratio to the modulus of the full complex integral has log rate $3/8$. [ExactResidue.lean](full/ExactResidue.lean#L50) checks the constant in the uniform limit. [GroupTails.lean](full/GroupTails.lean#L337) verifies the high-moment conclusion for the fixed witnesses of Theorem 1, before and after each smoothing.

## Scope of verification

The [build record](clean-build.txt) prints the 24 principal types. Their signatures use only Lean's Init library and Mathlib. The separate negation `MMSE.Audit.disproof` refers to the named proposition `Referee.GaussianChannelConjecture`. The audit includes both declarations.

The paper and the formal proofs establish the same main results. Some intermediate estimates differ. For example, [the uniform estimate](../lean/UPUniform.lean) uses an exponential bound that suffices for the iteration, while the manuscript derives a polynomial bound there. The [additional estimate](full/PacketBounds.lean#L185) proves this polynomial bound by splitting the logarithmic coordinate at $\pm 2\log N$. The [contour check](full/LocalContour.lean) treats the local evenness assumption in Lemma 14. Kernel checking covers the formal declarations. The translation between the article and those declarations requires mathematical review.

The [finite reference theorem](../lean/NPublic.lean) assumes a finite reference and a compact competitor. For two arbitrary compact inputs, the [transfer theorem](../lean/NClass.lean) proves equality of curves from flat agreement. Identification of the two laws in that generality remains open here. The three-site results give an open family of ambiguous eight-tuples and almost-everywhere identification at nine samples. Whether an exceptional eight-tuple works for all three-site laws remains open here.

## Relation to the Gaussian work

The [absolute-moment counterexample](https://arxiv.org/abs/2612.20988) supplied the central idea of Fourier cancellation on a logarithmic scale under a positivity constraint. The first uses periodicity from geometric scales. MMSE uses [dilation](../lean/UScale.lean), [local inversion](../lean/UTInverse.lean) and [positive corrections](../lean/UZSynthesis.lean) on the real line. The MMSE proof uses no mathematical result or Lean module from the earlier project. [NOTICE](../NOTICE) records the verification tools adapted from the [Gaussian repository](https://github.com/JALB-epsilon/bms-gaussian-counterexample/tree/4c8149c4e0dba3d13af1f0c624f595b44a06b40b).
