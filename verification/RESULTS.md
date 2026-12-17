# Manuscript results and Lean statements

The numbers and pages below refer to the [31-page manuscript](../paper/mmse-conjecture.pdf). The [statement guide](translation/README.md) compares the original conjecture with the two definitions of MMSE. Section 15 links to this guide and the supplementary proofs. The [build record](clean-build.txt) prints the principal statements and the [supplemental record](statements.txt) covers six additional files.

## The disproof and the positive results

The [conjecture](translation/PublishedQuestion.lean) and its [negation](translation/PublishedVerdict.lean) use the conditional expectation in the Gaussian channel. The [five proof checks](README.md#combined-replay) cover the formal disproof. The [comparison with prior work](ADVERSARIAL.md#scope-of-the-disproof) distinguishes unrestricted inputs from finite supports and from [Yamana's hypothesis of finite moments of all orders](https://doi.org/10.5281/zenodo.24962788).

## Main conclusions

| Result | Scope and formal evidence |
|---|---|
| Theorem 1, p. 1 | [TheoremOne.lean](TheoremOne.lean#L27) fixes the countably carried witnesses before quantifying over every smoothing variance $0<t<1$ and SNR $s\ge 0$. It includes positivity, the entire extensions, the density bound and the total variation estimate for $t\ge 1/2$. [GroupTails.lean](full/GroupTails.lean#L337) adds nonintegrability at every real order $p\ge 8000$ for the same witnesses and their smoothings. The [library witnesses](../lean/UCounterexample.lean) are stated on product spaces. [GaussianExtremality.lean](GaussianExtremality.lean) checks the equality case at a fixed positive SNR. |
| Theorem 2, p. 2 | [Finite reference](../lean/NPublic.lean#L28). Congruence means translation and either sign. The competitor has compact support. Agreement on an arbitrary infinite positive set, agreement on all positive levels, and flat agreement on a single sequence tending to zero are each equivalent to congruence. |
| Theorem 3, p. 2 | [Transfer](../lean/NClass.lean#L30). Each law can be compactly supported or a finite Gaussian mixture. The conclusion is equality of curves on the positive axis. |
| Theorem 4, p. 2 | [Mixture recovery](../lean/NMixturePublic.lean#L37). The smallest variance and its total weight agree. A common variance in the reference implies congruence of the discrete mixing laws. |
| Corollary 5, p. 2 | [Entropy identity](../lean/VEEquality.lean#L51), [witnesses](../lean/NHeatFailure.lean), [finite reference](../lean/NHeatPublic.lean#L16) and the [entropy alternative for mixtures](../lean/NMixturePublic.lean#L37). A fixed pair follows by applying the identity to the witnesses of Theorem 1. |
| Theorem 6, p. 3 | [Two asymptotic limits](../lean/HFinite.lean#L58) with nonzero coefficients, positive exponential rate at infinity, and $k$ zero or odd. The [uniform bound on the order at zero](../lean/HUniform.lean#L35) is existential. |
| Theorem 7, p. 3 | [Sampling results](../lean/SSSamples.lean). The almost-everywhere quantifier precedes the laws. The support bounds $n+1,m+1$ give $2n+2m<k$ for simultaneous identification and $2m<k$ for a fixed finite reference. |
| Theorem 17, p. 25 | [At most seven observations](../lean/ASeven.lean#L34), [open set of ambiguous eight-tuples](../lean/AXNine.lean#L12), [rescaling](TheoremOne.lean#L150) and [threshold of nine almost everywhere](../lean/AXNine.lean#L42). Whether a particular eight-tuple identifies every three-site law remains open in the paper. |
| Proposition 18, p. 25 | [Standardized three-site example](../lean/RThree.lean#L34) with first nonzero difference of order eight and limiting coefficient strictly between $-139$ and $-138$. This checks [Koide’s Proposition 12.2](https://doi.org/10.6084/m9.figshare.34909623.v3), including the bound $K(3)\ge 8$. |

The [discussion of earlier results](../README.md#finite-laws-and-earlier-results) distinguishes the contributions of Koide and Badalov from the extensions in this paper.

## Intermediate results

The links identify the arguments used by the formal proof. The [additional Lean files](full/README.md) treat bounds and hypotheses in the paper that go beyond the versions needed by the library.

| Result | Formal argument |
|---|---|
| Lemma 8, p. 5 | The [sector and mass conditions](../lean/UDSetup.lean#L12) give [analyticity](../lean/UDAnalytic.lean#L96) and [spacing and group bounds](../lean/UDRisk.lean#L18). The group estimate in Lean uses total mass and is uniform in the number of groups. |
| Lemma 9, p. 6 | [Groupwise cancellation](../lean/UECancel.lean#L27) retains the sum of variations, the matched order and the power of the group radius. |
| Lemma 10, p. 7 | The construction uses the [packet and batch bounds](../lean/UGSetup.lean) with a [pattern](../lean/UVPattern.lean#L79) of order $10^6$. [Finite synthesis](../lean/UDisproof.lean#L18) gives the weighted error bound and the required coefficient budget. |
| Lemma 11, p. 9 | The proof uses [analyticity and a packet bound](../lean/UPUniform.lean#L19) in the [weighted Fourier norm](../lean/UFSetup.lean#L16), together with [residual estimates](../lean/UWPrepared.lean#L12). [PacketBounds.lean](full/PacketBounds.lean#L185) proves the sharper polynomial bound in the paper with an explicit factor $2N^{600000}$ and $C=24$, the weighted norm bound $2N^{600024}$, and the [full residual decay](full/PacketBounds.lean#L227). |
| Lemma 12, p. 10 | The [moving lower bound](../lean/UBLower.lean#L52) gives the power loss times $\exp(-2N)$. At bounded frequencies the [normalized difference limit](../lean/UCNonzero.lean#L84) gives [nonvanishing of the normalized difference](full/PacketBounds.lean#L251) throughout a compact set. This excludes simultaneous zeros. [ResidueCheck.lean](ResidueCheck.lean) treats the point $z=N$. [ResidueWindow.lean](full/ResidueWindow.lean#L241) compares the absolute integral on $[N,N+1]$ with the modulus of the full complex integral. [ExactResidue.lean](full/ExactResidue.lean#L50) gives the uniform normalized limit $4\pi^3(1-i)$. |
| Lemma 13, p. 14 | [Rectangle hypotheses and conclusion](../lean/UJSetup.lean), [positive quadrature](../lean/UQuadrature.lean#L49) and [local approximation](../lean/UJApprox.lean#L55) give the finite exponential sum. |
| Lemma 14, p. 16 | [Small complex periods](../lean/ZPContour.lean#L106) and their negative-real specialization use the [flatness and vanishing definitions](../lean/ZSetup.lean#L50). The library uses the explicitly symmetrized function. [LocalContour.lean](full/LocalContour.lean) derives the full complex-disc conclusion from evenness near the origin and permits the radius threshold to depend on the expansion order. |
| Lemma 15, p. 17 | The [pole test](../lean/ZCPole.lean#L76) uses the vanishing period at small negative signal levels and uniform exponential approximation on the circle to deduce that the numerator vanishes at the selected zero. |
| Lemma 16, p. 17 | The [circle construction](../lean/ZGCircle.lean#L103) and [detection lemma](../lean/ZCDetect.lean#L142) select the contour for the finite-input models and impose the nonvanishing conditions. |
| Lemma 19, p. 27 | The [five-variable](../lean/AKChecks.lean) and [nine-variable](../lean/AYChecks.lean) rational certificates yield contractions in [dimension five](../lean/AKContract.lean) and [dimension nine](../lean/AYContract.lean). The [five-variable](../lean/ADContract.lean#L61) and [nine-variable](../lean/AYIdentify.lean#L81) arguments control derivative kernels. The [site bounds](../lean/AYBounds.lean) and [probability products](../lean/AYProduct.lean#L53) supply the side conditions. |

## Scope of the checks

The [verification guide](README.md) distinguishes the Lean kernel replay, Lean4Lean replay and the public-theorem export checked by Nanoda, con-ron and con-leche. The [combined check](full/README.md) includes the additional proof modules and exports private and generated declarations as well. The counts refer to overlapping collections of declarations. These tools check the formal proofs. Comparing the statements with the mathematical prose, including the differences recorded above, requires reading both.
