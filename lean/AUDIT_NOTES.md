# Audit Notes

## Target paper edition
- **Title:** *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi* (`v1.05`)
- **TeX MD5:** `e813b4737889c817607f09ce419dbcbd`
- **PDF MD5:** `056f00ff84d4ad1887472ab7c4167112`

## Claim-map accounting
- **Mapped declarations (`CLAIM_MAP.tsv`):** 48 distinct Lean declarations across 48 mapped rows, all verified against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom kernel axioms.
- **Unmapped rows (`CLAIM_MAP.tsv`):** 14 rows explicitly documented as `not proved yet` (5 arithmetic-geometric/monodromy/upstream layers: `C11a`, `C12d`, `C13a`, `C13b`, `T11`) or `not formalized` (9 rows: `S2` upstream summary of `[OAI-Mon26, OAI-Sch26]`, `C01c` valence formula, `C03a` analytic Weierstrass/Fourier formulas, `C08c` affine locus/Deligne Hodge weights, `F1T1` figures/table, `R56` Remark 5.6, `S6` Section 6 Discussion, `OQ1` Conjecture 6.1, `OQ2` Open Question 6.2).

## External premises and referee status
All external premises enter as explicit hypotheses in `ModularSchanuel/Defs/Upstream.lean` (none as kernel axioms):
1. `NonCMRegularity τ` — pointwise condition `E₄ τ ≠ 0 ∧ E₆ τ ≠ 0` (classical valence-formula consequence; analytic proof listed as `C01c`, `not formalized`).
2. `GelfondSchneiderHyp` — **Refereed** (Gel'fond 1934, p. 628; Schneider 1935).
3. `ExistsQbarModelOfCM` — Classical CM theory; paper reference supported via Sebbar `v1` (`arXiv:2610.30025v1`, Prop. 4.1, Cor. 11.1).
4. `BW25CMQuasiPeriodHyp` — **Refereed** (Bertolin–Waldschmidt 2025, *Hardy–Ramanujan J.* 48, Part A, eq. (3.5), primitive quadratic equation).
5. `ChudnovskyPeriodHyp` — **Refereed** (Chudnovsky, ICM 1978, p. 343 Cor. 2; also 1976).

Upstream preprints `[OAI-Mon26]` and `[OAI-Sch26]` (December 2026, commit `0a7d702`) are external preprints; their geometric/arithmetic-monodromy constructions are NOT wrapped into Lean premises and remain explicitly unformalized (`S2`, `C11a`, `C12d`, `C13a`, `C13b`, `T11`).

## Route differences
- **Lemma 3.1(2):** Differentiates `j · (E₄³ - E₆²) = 1728 E₄³` and `Dj · (E₄³ - E₆²) = -1728 E₄² E₆` via Mathlib's product rule and `normalizedDerivOfComplex_E₄`/`E₆` rather than quotient rule.
- **Lemma 4.1:** Proves the stronger abstract-subgroup surjection theorem for all `G ≤ H(F)` over any characteristic-0 field `F` via conjugation by `diag(b / b₀, 1)` once `SL₂(F)` perfectness gives a nontrivial kernel element. Covers geometric/field points (`F = F̄`); scheme-theoretic descent over non-algebraically-closed fields is separate.
- **Corollary 5.3:** Takes Theorem 1.1 eq. (1), applies `gensF2_le_weierstrass_field`, and drops algebraic `g₂, g₃ ∈ Qbar` directly rather than specializing eq. (3).
- **Corollary 5.4(3):** Adjoins `g₂` directly to `latticeField L` and proves `g₃` algebraic via `g₃² = ((j - 1728) / (27 j)) g₂³`, rather than introducing a homothety scalar `α`.
- **Corollary 5.5(3):** Deduces `E₂(g • τ) = 0` directly from `d₀ η₁ + c₀ η₂ = 0` via Mathlib's `EisensteinSeries.E2_slash_action`, eliminating any external quasi-period transformation hypothesis.

## Verification notes
- **Whole-tree verified commit:** `0e9e7e619073595561699a446abcae74c8384a2d` (Lean `v4.35.0`, Mathlib `v4.35.0`; carry-over edits touch only documentation, maps, and `FROZEN_STATEMENTS_SHA256SUMS`, with zero `.lean`, `.json`, `.toml`, or `AUDIT.md` changes).
- **Clean build & `./scripts/check.sh`:** PASS (`49.88 s`, peak RSS `3,720,736 KiB`); 48 mapped + 15 headline declarations depend solely on `[propext, Classical.choice, Quot.sound]`; `git status` empty.
- **Module replay & six full-export checker runs:** 10 declaration-bearing modules replayed (empty root); full export (`350` requested, `66,548` records, SHA-256 `bae1a5fb811a0b2de24ce94f505a3375e5692ecfca9d6c96a1841d3118608b77`, peak RSS `3,979,224 KiB`) passed all six export checker runs (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, bundled `nanoda` [0 typechecking errors, 1 pretty-printer message `"Unable to print axioms"`], `con-leche --verified`, `con-ron --verified`).
- **Three `lake comparator` runs (`48` declarations, `3` standard axioms):** standard mode PASS, `--paranoid` mode PASS, and standalone external `nanoda 0.4.32` PASS.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
