# Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with π

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/BUQNL.LMNEU  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25558619  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25142724  
**Hexagon:** https://hexagonmath.org/2612.01582  

## Abstract

We prove Nesterenko's (2001) five-number conjecture, the one-point modular Schanuel conjecture with derivatives, and the transcendence of every zero of Ramanujan's weight-two Eisenstein series. Building on the December 2026 period-monodromy and Kummer-image preprints of OpenAI together with Serre's open image theorem and Legendre $\Gamma(2)$ monodromy, we show that for every non-CM point $\tau$ in the upper half-plane $\mathbb{H}$ with nome $q = e^{2\pi i \tau}$, the field $\overline{\mathbb{Q}}(q, \tau, \pi, E_2(\tau), E_4(\tau), E_6(\tau)) = \overline{\mathbb{Q}}(q, \tau, \pi, j(\tau), j'(\tau), j''(\tau))$ has transcendence degree at least $5$ over $\overline{\mathbb{Q}}$. This yields five-fold algebraic independence at every zero of $E_2$, every non-CM algebraic point $\tau$, and every algebraic nome $q$, and settles Sebbar's quasi-period ratio and sharp arbitrary-lattice conjectures. The proof operates entirely inside the single fixed five-dimensional group $\mathrm{GL}_2 \ltimes_{\det} \mathbb{G}_a$ via $2$-adic monodromy surjectivity and a uniform jet-filtration bound.

## Files

- `paper/nesterenko_five_number_conjecture_v3.pdf` — Preprint PDF (`v3`, 19 pages).
- `paper/nesterenko_five_number_conjecture_v3.tex` — Standalone public LaTeX source (`v3`; single file with all figures inlined, compiles with `pdflatex`).
- `lean/`, `comparator/` — Verified Lean 4 formalization companion (pinned at tag [`v2`](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/v2/lean)).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 23 of 48 checked statements are proved unconditionally (oriented-lattice non-vacuity, discriminant nonvanishing, Legendre–Weierstrass identities, the determinant and homogeneity steps of Section 3 and Lemma 3.1 part 1 for an oriented-lattice tuple, Section 4.1 group, discrepancy, dimension, zero-ideal, and translation steps, Lemma 4.1 in field-point form over characteristic zero, Proposition 4.2 unipotent-span and non-root-of-unity steps, and the combinatorics and linear-algebraic jet contradiction of Section 4.3), and 25 (Legendre-model non-vacuity, the remaining Section 3 and Lemma 3.1 parts 2–3 and Remark 3.2 equivalences, the conditional Case 2A and Proposition 4.2 surjection steps of Section 4.2, the three equivalent forms of Theorem 1.1, and Corollaries 5.1–5.5) are proved from pointwise nonvanishing of E_4 and E_6 in NonCMRegularity, the Section 4.2 monodromy and period-orbit hypotheses, the central transcendence-degree lower bound of Theorem 1.1, and the classical inputs of Gel'fond-Schneider (1934, 1935), CM Weierstrass model existence (Sebbar, 2026), Bertolin-Waldschmidt (2025), and Chudnovsky (1976), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The analytic Weierstrass integral derivations of Section 3, the arithmetic-geometric and monodromy derivations of Section 4 yielding the central lower bound of Theorem 1.1, and the unconditional statements of Theorem 1.1 and Corollaries 5.1–5.5 are not formalized as stated.

## Rights

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:10:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981298** (`2026-12-23 09:35:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
