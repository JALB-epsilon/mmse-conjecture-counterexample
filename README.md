# The MMSE conjecture: false in general, true for finite laws

**Jose Antonio Lara Benitez**

[Manuscript](paper/mmse-conjecture.pdf) · [LaTeX source](paper/mmse-conjecture.tex)

Let $Z$ be standard Gaussian noise independent of a real input $X$. The function

$$M_X(s)=\mathbb E[(X-\mathbb E[X\mid \sqrt{s}X+Z])^2]$$

is the minimum mean-square error at signal-to-noise ratio $s$. [Guo, Wu, Shamai and Verdú, Conjecture 1](https://arxiv.org/pdf/1004.3332#page=19) asks whether the whole curve determines a centered law up to reflection.

**General inputs.** Two centered, unit-variance laws can agree for every $s\ge 0$ and remain distinct up to reflection. One construction uses countably many atoms. A second gives strictly positive densities with entire extensions in any total variation neighborhood of the standard Gaussian.

**Finite inputs.** Any infinite subset of the positive signal-to-noise ratios determines a finite law up to translation and reflection among all compactly supported competitors. For two arbitrary bounded inputs, agreement to every order along one positive sequence tending to zero determines the entire curve. Whether equality of the curve identifies every compactly supported input remains open here.

**Entropy and finite samples.** The counterexamples have equal entropy at every positive time along Gaussian heat flow. Infinitely many heat times identify a finite reference among compactly supported laws. For laws on at most three sites, nine is the sharp almost-everywhere sampling threshold. The appendix gives explicit rational certificates for the three-site results.

## AI assistance

The manuscript describes extensive use of OpenAI’s Astra and Anthropic’s Claude Fable in developing and checking the mathematics. OpenAI Codex assisted with the research, Lean formalization, verification scripts and writing.
