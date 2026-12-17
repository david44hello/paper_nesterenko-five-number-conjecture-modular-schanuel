# ModularSchanuel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel).

This folder contains the Lean 4 formalization of the algebraic, differential, group-theoretic, linear-algebraic, combinatorial, and transcendence-degree core of *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi*. All 48 mapped declarations in `ModularSchanuel/Paper/Statements.lean` (23 `PROVED` and 25 `PROVED GIVEN` in `CLAIM_MAP.tsv`) are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom kernel axioms. Theorem 1.1's central lower bound remains open in Lean; the three Theorem 1.1 transfers assume the `F₁` lower bound, and the five arithmetic corollaries (Corollaries 5.1–5.5) use the `F₂` lower bound where needed together with explicit classical hypotheses (pointwise `E₄, E₆ ≠ 0`, source-level Gel'fond–Schneider, CM Weierstrass model existence, the Bertolin–Waldschmidt CM quasi-period relation, and Chudnovsky's CM period theorem). The formalized core under the stated lattice identities and pointwise nonvanishing assumptions where needed covers the Legendre–Weierstrass and Ramanujan differential/field equivalences (Lemma 3.1 and Remark 3.2, using Mathlib's `E2`, `E₄`, `E₆`, and `Δ`), the group surjection criterion for `GL₂ ⋉_det Gₐ` (Lemma 4.1, in field-point form over any characteristic-0 field), the unrestricted polynomial dimension `choose(d + 5, 5)`, zero defining ideal `I_d = 0`, dense-subgroup dual orbit spanning, and the Section 4.3 exponent, packet-degree, rank-nullity jet-kernel dimension, hockey-stick, and mean-jet-order contradiction. The analytic Weierstrass/valence foundations and the arithmetic-geometric monodromy and sheet/frame/orbit layers (including all upstream results from the December 2026 OpenAI preprints) are not formalized here and are listed explicitly in `CLAIM_MAP.tsv`.

For a guide to the layout, assumptions, proof routes, and verification record, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install [elan](https://github.com/leanprover/elan) (which installs the pinned Lean toolchain from `lean-toolchain`), then run from this `lean/` directory:

```sh
./scripts/check.sh
```

A successful run ends with:

```text
Audited 48 distinct declarations across 48 mapped rows (14 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
