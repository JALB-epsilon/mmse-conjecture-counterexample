# Manuscript and verification history

The dates below record repository changes and checks. The [manuscript](paper/mmse-conjecture.pdf) and [proof guide](verification/RESULTS.md) give the current statements. Times use Pacific standard time (UTC−08:00).

## Manuscript revisions

The current revision is [manuscript-2026-12-23-r7](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-23-r7). It adds the second version of the article and the Lean proofs written for it in [`version2/`](version2/README.md) and leaves the library, the first manuscript and their records unchanged. The preceding revision is [manuscript-2026-12-16-r5](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r5). It traces the main idea to my answer to the Gaussian characterization question of Braverman, Mallows and Shepp. It also cites Yamana’s Theorem 1.1(b) and states the scope of the five proof checks. All 19 numbered mathematical statements and all 483 Lean proof modules are unchanged from the third revision.

| Revision | Contents |
|---|---|
| [manuscript-2026-12-23-r7](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-23-r7) | Second version of the article, with a formal proof of every numbered statement. |
| [manuscript-2026-12-23-r6](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-23-r6) | Earlier text of the second version, with the same results and proofs. One folder and the Lean files of this version had other names. |
| [manuscript-2026-12-16-r5](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r5) | First version, arXiv v1. Manuscript with the original question, Gaussian counterexample, Yamana citation and five proof checks. |
| [Revision 4](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/91c812994a99549d9750b6bf83fb5ca2161376eb) | Intermediate revision with the Yamana citation and the verification summary. |
| [manuscript-2026-12-16-r3](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r3) | First edition with numbered section files and a PDF compiled from the source ZIP. |
| [manuscript-2026-12-16-r2](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16-r2) | Earlier single-file edition with corrected attribution and combined verification records. |
| [manuscript-2026-12-16](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/tree/manuscript-2026-12-16) | Historical draft before the attribution corrections and combined checks. |

## Selected commits

| Date and time | Commit | Change |
|---|---|---|
| 2026-12-16 12:35:02 | [993ee0d](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/993ee0d1176752b9d92fd98bc075cbf71b99a8c6) | Manuscript on the counterexample and finite identification. |
| 2026-12-16 12:43:15 | [87dbca0](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/87dbca0b803f02dfad65ed7f80cb9f58ecee44da) | First complete Lean source tree and audit tools. |
| 2026-12-16 13:13:23 | [97268d5](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/97268d5900e99e905cfa49017b5c92fbe525c8d6) | Statement on a common probability space and verification records. |
| 2026-12-16 13:42:57 | [48e074f](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/48e074f2e8ec58ab4f74ca22397015f961dcd56c) | Origin of the construction in the Gaussian paper and software citation. |
| 2026-12-16 14:09:11 | [f494aad](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/f494aadddfaf06a20f0960d1b08954687c3d5867) | Theorem 1 with a fixed pair for every smoothing variance. |
| 2026-12-16 15:06:02 | [d9254cf](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/d9254cfa46f125db84dd5cf50aa75348cf896c77) | Gaussian extremality and the pointwise residue comparison. |
| 2026-12-16 16:21:36 | [09162ca](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/09162cac02a44208b8f04270b7ddaebcb390245b) | Conditional expectation and estimator formulations of the published conjecture. |
| 2026-12-16 16:33:00 | [f514bf8](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/f514bf88b54f296ad29dfa9c8240444fa863f9eb) | Attribution of the Gaussian idea, acknowledgments and AI disclosure. |
| 2026-12-16 17:29:54 | [932913e](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/932913e35f4ffc37455bc53dadd2107d3b2f42ec) | Corrected finite-law attribution, counterexample title and combined proof checks. |
| 2026-12-16 17:32:29 | [c1078b1](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/c1078b17cad8138d8a771cf717e282e4ff91e0d6) | Recorded the verification methods and linked the manuscript to the proof revision. |
| 2026-12-16 17:49:35 | [bf29898](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/bf298981087f330fa337bcdd2b807c6a2784aa7c) | Linked the manuscript to the repository and checked the ZIP, PDF and proof digest together. |
| 2026-12-16 18:25:09 | [8270369](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/82703697bb18243b732aa09a86b650d2d2667988) | Organized the source by section and compiled the PDF from the archive. |
| 2026-12-16 18:57:59 | [91c8129](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/91c812994a99549d9750b6bf83fb5ca2161376eb) | Cited Yamana and documented the five checks of the formal disproof. |
| 2026-12-16 19:07:20 | [96b1c8a](https://github.com/JALB-epsilon/mmse-conjecture-counterexample/commit/96b1c8ab1cda410870401335d5c9d2b8c9bac5be) | Linked the Gaussian construction to the question on page 245 of Braverman, Mallows and Shepp. |

## Verification of the revised manuscript

The times record completion of the local runs. The [reproduction instructions](verification/full/README.md#reproduction) specify the software versions and checks.

| Date and time | Check |
|---|---|
| 2026-12-16 16:21:34 | [Six statement supplements](verification/statements.txt) replayed with the library. |
| 2026-12-16 16:23:35 | [Clean library build and fresh kernel replay](verification/clean-build.txt) completed for 465 modules. |
| 2026-12-16 16:27:17 | [Library export](verification/external.txt) checked by three readers. |
| 2026-12-16 16:37:27 | [Conditional expectation and minimum risk](verification/translation/README.md) checked in two formulations. |
| 2026-12-16 16:39:22 | [Four altered claims](verification/translation/evidence/controls.txt) rejected. |
| 2026-12-16 17:15:42 | [Dependency inspection](verification/full/evidence/dependencies.txt) checked the separate risk calculation and the shared analytic proof. |
| 2026-12-16 17:20:06 | [Fresh kernel replay](verification/full/evidence/kernel.txt) completed for 465 library modules and 18 supplements. |
| 2026-12-16 17:26:12 | [Combined check](verification/full/evidence/readers.txt) covered all 6,654 safe declarations and 3,606 public theorem names. |
| 2026-12-16 18:55:10 | A clean rebuild audited 6,395 declarations in the 465 library modules. |
| 2026-12-16 19:01:46 | A fresh kernel replay passed on all 483 proof modules with the same source digest. |
| 2026-12-16 19:08:05 | Lean4Lean and the three export readers reproduced the [combined verification record](verification/full/evidence/readers.txt) byte for byte. |

## Source and archive identity

The [combined source digest](verification/full/evidence/kernel.txt) covers the relative paths and contents of the 483 Lean proof modules. The [manifest](verification/full/SHA256SUMS) covers the additional sources, verification tools and evidence. Run `python3 verification/check.py` from the repository root to compare the sources, records and [arXiv archive](paper/mmse-conjecture-arxiv.zip).

Section 1.4 cites the [question of Braverman, Mallows and Shepp](https://doi.org/10.1137/1140027) and [my earlier counterexample](https://arxiv.org/abs/2612.20988). The manuscript credits Koide and Badalov for their earlier finite results and Yamana for the three reference families with competitors having moments of all orders. The [discussion of prior work](README.md#finite-laws-and-earlier-results) and [citation file](CITATION.cff) identify the versions used.

Section 15 links to the repository and gives the first sixteen hexadecimal digits of the digest of the 483 proof sources. The LaTeX digest covers all 21 files. In filename order, hash the UTF-8 basename, a zero byte and the binary SHA-256 of the file contents into one SHA-256 stream. The [release check](verification/release.py) compares the advertised tag with the local and remote commits.

| Material | SHA-256 |
|---|---|
| [Lean proof sources](verification/full/evidence/kernel.txt) | `c24b7cdc89dab8742b8ca8fac209ad52cf79cbf2dcf0abb1db8de8bd52da2bdd` |
| [LaTeX sources](paper/) | `9caf9ccfa4a03a852fca6c0eb49b9212f1941689ed6dfca17c72f68c53924d4e` |
| [Repository PDF](paper/mmse-conjecture.pdf) | `ddd5dfb49601ae0b6f346463a7a65989b77079b84feced90c58120d37c41320f` |
| [arXiv ZIP](paper/mmse-conjecture-arxiv.zip) | `1ba0e532e84506411569f4fc04bda1f4c8e99cd237903b1c8cc6a01ffa1cfdf9` |
