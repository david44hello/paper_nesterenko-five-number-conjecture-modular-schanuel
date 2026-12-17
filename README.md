# Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with π

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25142724](https://doi.org/10.5281/zenodo.25142724) ([v2: 10.5281/zenodo.25355487](https://doi.org/10.5281/zenodo.25355487)) | [Hexagon 2612.01582](https://hexagonmath.org/2612.01582)

## Abstract

We prove Nesterenko's (2001) five-number conjecture, the one-point modular Schanuel conjecture with derivatives, and the transcendence of every zero of Ramanujan's weight-two Eisenstein series. Building on the December 2026 period-monodromy and Kummer-image preprints of OpenAI together with Serre's open image theorem and Legendre $\Gamma(2)$ monodromy, we show that for every non-CM point $\tau$ in the upper half-plane $\mathbb{H}$ with nome $q = e^{2\pi i \tau}$, the field $\overline{\mathbb{Q}}(q, \tau, \pi, E_2(\tau), E_4(\tau), E_6(\tau)) = \overline{\mathbb{Q}}(q, \tau, \pi, j(\tau), j'(\tau), j''(\tau))$ has transcendence degree at least $5$ over $\overline{\mathbb{Q}}$. This yields five-fold algebraic independence at every zero of $E_2$, every non-CM algebraic point $\tau$, and every algebraic nome $q$, and settles Sebbar's quasi-period ratio and sharp arbitrary-lattice conjectures. The proof operates entirely inside the single fixed five-dimensional group $\mathrm{GL}_2 \ltimes_{\det} \mathbb{G}_a$ via $2$-adic monodromy surjectivity and a uniform jet-filtration bound. The algebraic and differential steps, and the deductions of the arithmetic corollaries from the main lower bound, are verified in Lean.

## Files

- `paper/paper_107-A_D_v2_ab30d5f9.pdf` — Preprint PDF (`v2`, 19 pages; MD5 `ab30d5f97e9b0e04fd930efb25fa5a34`)
- `paper/paper_107-A_D_v2.tex` — LaTeX source (`v2`; single file with all figures inlined, compiles with `pdflatex`; MD5 `b3aa1bfb95c88151c58a0710646cc14c`)
- `lean/`, `comparator/` — Lean 4 formalization companion (see below)

## Formal Verification Companion

The algebraic and differential steps of the proof, and the deductions of the arithmetic corollaries from the main lower bound, are formalized in Lean 4 at the tagged companion [`tree/v2/lean`](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/v2/lean) (Apache-2.0; zero custom axioms; checked with `lake comparator` using nanoda 0.4.32). The central lower bound of Theorem 1.1 is not formalized in Lean; see `lean/WHAT_TO_READ.md` for the exact scope and the explicit classical hypotheses.

## Rights

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE`).
