# What to read

## Scope of formalization

This Lean 4 library formalizes the pure algebraic, differential, group-theoretic, linear-algebraic, combinatorial, and transcendence-degree core of *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi* (`v1.05`, TeX MD5 `e813b4737889c817607f09ce419dbcbd`, PDF MD5 `056f00ff84d4ad1887472ab7c4167112`). Every mapped theorem in `ModularSchanuel/Paper/Statements.lean` (48 declarations across 48 mapped rows of `CLAIM_MAP.tsv`) is proved without `sorry` and without custom kernel axioms, depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized core (23 `PROVED` unconditionally; 9 `PROVED GIVEN NonCMRegularity` under stated lattice identities and pointwise nonvanishing where needed)
- **Non-vacuity witnesses (`NV1`, `NV2`):** Every `τ ∈ ℍ` admits an `OrientedLattice τ`, and every `τ ∈ ℍ` satisfying `NonCMRegularity τ` admits a `LegendreModel τ`.
- **Section 3 & Lemma 3.1 (`C01a`–`C07`):**
  - `E₄(τ)³ - E₆(τ)² ≠ 0` for every `τ ∈ ℍ` (proved directly from Mathlib's `ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq` and `ModularForm.discriminant_ne_zero`).
  - Legendre–Weierstrass coordinate equivalence, `Δ(λ) = 16 λ² (1 - λ)²`, `weierstrassJ(g₂(λ), g₃(λ)) = legendreJ(λ)`, non-CM `λ` exclusions, and `det P_E = θ ≠ 0`.
  - Lemma 3.1(1) homogeneity identities (`eq. (9)`) from the normalized-lattice Fourier relations encoded in `OrientedLattice`.
  - Lemma 3.1(2) (`eqs. (10)–(11)`): exact first and second derivatives `j'`, `j''`, `Dj`, `D²j`, rational inversion for `E₄, E₆, E₂`, and exact field equality `Qbar(π, E₂, E₄, E₆) = Qbar(π, j, j', j'')`, proved directly on Mathlib's analytic `E2`, `E₄`, `E₆`, and `normalizedDerivOfComplex` (given pointwise `NonCMRegularity τ`).
  - Lemma 3.1(3) & Remark 3.2: identical algebraic closures in `ℂ` and identical transcendence degrees over `Qbar` for `F₁`, `F₂`, `F₃`, general short Weierstrass models algebraic over `ℚ(j(τ))`, and arbitrary lattice scalings with `g₂, g₃` adjoined.
- **Section 4.1, Lemma 4.1, and Proposition 4.2 algebraic steps (`C08a`–`C10b`, `C12a`–`C12b`):**
  - Group laws of `H(F) = GL₂(F) ⋉_det F`, multiplicative torus action, discrepancy formula `c(w)⁻¹ σ(w)`, exact dimension `N_d = finrank F (PolySpaceAd F d) = choose(d + 5, 5)` (`eq. (12)`), zero defining ideal `I_d = 0` over any infinite field, left-translation identity `(e₀ ∘ L_g)(P) = P(g⁻¹)`, and dual orbit spanning (`sec4_3_orbit_dual_span_top`) for any Zariski-dense subgroup `Γ ≤ H(F)`.
  - **Lemma 4.1 (`lemma_4_1_sl2_perfect`, `lemma_4_1_surjection`):** Over any characteristic-0 field `F`, `SL₂(F)` is perfect and any subgroup `G ≤ H(F)` with surjective `pr₁` and `pr₂` equals `⊤` (in particular covering Zariski-closed subgroups at geometric points over an algebraic closure `F̄`; scheme-theoretic descent over non-algebraically-closed fields is outside the library).
  - Unipotent powers `U₀^m, U₁^m` and `sl₂(F) = ker(trace)` Lie-bracket spanning (`C12a`), plus metric exclusion of roots of unity (`C12b`).
- **Section 4.3 combinatorics and linear-algebraic jet contradiction (`C13`, `C15`, `C14a`–`C14e`):**
  - Step 1 exponent and integer selection `(α, β₋, β₊, L₀, d)`, Step 3(3) packet-degree and dyadic bounds for `m = ⌊ε log₂ k⌋`, Step 4 exact hockey-stick identity, jet-codimension monotonicity, exact factorwise ratio bound `choose(L₀ d + 4, 5) / choose(d + 5, 5) ≤ L₀⁵`, rank-nullity jet-kernel codimension for any linear jet map `J : PolySpaceAd F d →ₗ W`, and the complete mean-jet-order contradiction under `d_W ≤ 4`.

### Clean conditional reductions proved in Lean
- **Section 4.2 conditional reductions (`C11`, `C12c`):** Case 2A arithmetic contradiction (`G₂` surjectivity + period-orbit bound `5` contradicts `trdeg ≤ 4` via Lemma 4.1) and Proposition 4.2 surjection assembly via Lemma 4.1.
- **Theorem 1.1 equivalence reductions (`C16a`–`C16c`):** Transfer of `trdeg_{Qbar} F₁ ≥ 5` to `eqs. (1)`, `(2)`, and `(3)` for non-CM `τ` with `NonCMRegularity τ`.
- **Corollaries 5.1–5.5 (`C17a`–`C21c`):** All five arithmetic transcendence-degree corollaries deduced from Theorem 1.1 (`trdeg_{Qbar} F₂ ≥ 5`) together with explicit source-level classical inputs (`GelfondSchneiderHyp` for Corollary 5.2; `ExistsQbarModelOfCM`, `BW25CMQuasiPeriodHyp`, and `ChudnovskyPeriodHyp` for Corollary 5.5(1)). Corollary 5.5(3) (`[η₁ : η₂] ∈ P¹(ℚ)`) uses Mathlib's `EisensteinSeries.E2_slash_action` directly with no external quasi-period transformation assumption.

## Explicit external inputs (all in `ModularSchanuel/Defs/Upstream.lean`)

1. **`NonCMRegularity τ`** (pointwise hypothesis `E₄ τ ≠ 0 ∧ E₆ τ ≠ 0`): classical modular-form valence-formula consequence for non-CM `τ ∈ ℍ`.
2. **`GelfondSchneiderHyp`** (Refereed: Gel'fond 1934, *Sur le septième problème de Hilbert*, Izv. Akad. Nauk SSSR, p. 628; Schneider 1935): `α ∈ Qbar \ {0, 1}, β ∈ Qbar \ ℚ, exp w = α → exp(β w) ∉ Qbar`.
3. **`ExistsQbarModelOfCM`** (Classical CM theory; cited in paper via Sebbar, *Zeros of E₂, quasi-periods, and Schwarz maps*, arXiv:2610.30025v1, Prop. 4.1 and Cor. 11.1): every CM `τ ∈ ℍ` admits a short Weierstrass model `E/Qbar` (`g₂, g₃ ∈ Qbar`).
4. **`BW25CMQuasiPeriodHyp`** (Refereed: Bertolin–Waldschmidt, *Hardy–Ramanujan J.* 48 (2025), Part A, eq. (3.5)): for a primitive quadratic equation `A + B τ + C τ² = 0` (`A, C > 0`) and a `Qbar`-model `L`, there exists `κ ∈ Qbar` with `A η₁ - C τ η₂ - κ ω₂ = 0`.
5. **`ChudnovskyPeriodHyp`** (Refereed: Chudnovsky, ICM 1978, p. 343 Cor. 2; also Dokl. Akad. Nauk Ukrain. SSR 1976): for a CM `τ ∈ ℍ` and a `Qbar`-model `L`, `trdeg_ℚ ℚ(π, ω₁) = 2`.

In addition, `OrientedLattice τ` in `ModularSchanuel/Defs/Modular.lean` encodes Legendre's relation (`η₁ ω₂ - η₂ ω₁ = θ`) and the classical normalized-lattice Fourier/homogeneity equations for `g₂, g₃, η₁`.

## What is NOT formalized (14 explicit unmapped rows in `CLAIM_MAP.tsv`)

- **Section 2 (`S2`):** Summary of the four upstream statements imported from the December 2026 OpenAI preprints `[OAI-Mon26, OAI-Sch26]`.
- **Section 3 analytic foundations (`C01c`, `C03a`):** Analytic Weierstrass integrals, Legendre's relation, normalized-lattice Fourier expansions, and the valence-formula proof that non-CM `τ` satisfies `E₄ τ ≠ 0 ∧ E₆ τ ≠ 0`.
- **Section 4 arithmetic-geometric & monodromy layers (`C08c`, `C11a`, `C12d`, `C13a`, `C13b`, `T11`):** Smooth affine Zariski locus `W/K₀`, Deligne mixed Hodge weights, Case 2A / Proposition 4.2 monodromy derivations (`[Ser72]`, `[Sti15 Lem. 16]`, `[OAI-Sch26 Lem. 3.1]`, `[OAI-Mon26 Thm. 7.3]`), Section 4.3 Steps 2–3 (`[OAI-Sch26 §5.1]`, `[OAI-Mon26 Prop. 2.1, Lem. 4.2, Thms. 5.2, 5.5, 6.1, Prop. 7.1]`), and the resulting unconditional derivation of `trdeg_{Qbar} F₁ ≥ 5`.
- **Expository & open items (`F1T1`, `R56`, `S6`, `OQ1`, `OQ2`):** Figures 1–3, Table 1, Remark 5.6, Section 6 Discussion, Conjecture 6.1, and Open Question 6.2.

## Route differences from the printed proof

- **Lemma 3.1(2):** Rather than applying the quotient rule directly to `j = 1728 E₄³ / (E₄³ - E₆²)`, the Lean proof differentiates the polynomial product identities `j · (E₄³ - E₆²) = 1728 E₄³` and `Dj · (E₄³ - E₆²) = -1728 E₄² E₆` using Mathlib's `normalizedDerivOfComplex_mul` and `normalizedDerivOfComplex_E₄`/`E₆`, which holds globally on `ℍ` without needing local nonvanishing of `E₄`.
- **Lemma 4.1:** Over any characteristic-0 field `F`, the Lean proof establishes the stronger purely group-theoretic statement for every subgroup `G ≤ H(F)` (without requiring Zariski-closedness): once `SL₂(F)` perfectness produces a nontrivial element `(I₂, b₀) ∈ ker(pr₁|_G)`, conjugating by lifts of `diag(b / b₀, 1)` fills `{I₂} × F` immediately.
- **Corollary 5.3:** Rather than specializing Theorem 1.1 eq. (3), the Lean proof takes Theorem 1.1 eq. (1) (`trdeg_{Qbar} F₂ ≥ 5`), applies `gensF2_le_weierstrass_field`, and drops the algebraic invariants `g₂, g₃ ∈ Qbar` directly.
- **Corollary 5.4(3):** Rather than introducing a homothety scalar `α` relating `Λ` to `Λ_λ`, the Lean proof adjoins `g₂` directly to `latticeField L` and proves `g₃` algebraic over that extension via `g₃² = ((j - 1728) / (27 j)) g₂³`, giving `trdeg_{Qbar} L_Λ ≥ 5 - 1 = 4`.
- **Corollary 5.5(3):** Rather than invoking an external quasi-period basis-change axiom, the Lean proof derives `E₂(g • τ) = 0` directly from `d₀ η₁ + c₀ η₂ = 0` using Mathlib's `EisensteinSeries.E2_slash_action`.

## File map

- `ModularSchanuel/Defs/Transcendence.lean` — `Qbar`, `QbarAdjoin`, `trdegQbar`, `algClosureInC`, `AlgIndepQbar`, `IsCM`, `IsNonCM`
- `ModularSchanuel/Defs/Modular.lean` — `theta`, `nome`, `jInvariant`, `jDeriv`, `jDeriv2`, `jLogDeriv`, `jLogDeriv2`, `legendreJ`/`G2`/`G3`/`Delta`, `OrientedLattice`, `LegendreModel`, `gensF1..F3`
- `ModularSchanuel/Defs/GroupH.lean` — `GroupH`, `GroupGmGa`, `pr1`, `pr2`, `torusMatrix`, `PolySpaceAd`, `evalAtH`, `evalLinear`, `legendreU0`/`U1`
- `ModularSchanuel/Defs/Upstream.lean` — explicit external premises (`NonCMRegularity`, `GelfondSchneiderHyp`, `ExistsQbarModelOfCM`, `BW25CMQuasiPeriodHyp`, `ChudnovskyPeriodHyp`)
- `ModularSchanuel/Proofs/Section3Legendre.lean` — `NV1`–`NV2`, `C01a`–`C05b`
- `ModularSchanuel/Proofs/Section3Fields.lean` — `Qbar`/`trdegQbar` library, `C05c`, `C06a`–`C07`, `C16a`–`C16c`
- `ModularSchanuel/Proofs/Section43Combinatorics.lean` — `C13`, `C15`, `C14a`–`C14e`
- `ModularSchanuel/Proofs/GroupHLemma41.lean` — `C08a`–`C10b`, `C12a`–`C12c`
- `ModularSchanuel/Proofs/Corollaries.lean` — `C11`, `C17a`–`C21c`
- `ModularSchanuel/Paper/Statements.lean` — all 48 mapped declarations
- `PrintAxioms.lean` — quick standalone `#check` and `#print axioms` script for headline declarations

## Verification record

Whole-tree verification ran on commit `0e9e7e619073595561699a446abcae74c8384a2d` (Lean `v4.35.0`, Mathlib `v4.35.0`); subsequent edits touch only documentation, claim/step maps, and the five-file `FROZEN_STATEMENTS_SHA256SUMS` lock with zero changes to any `.lean`, `.json`, `.toml`, or `AUDIT.md` file:

- **Clean build & axiom audit (`./scripts/check.sh`):** PASS from empty (`49.88 s`, peak RSS `3,720,736 KiB` / `~3.55 GiB`). All 48 mapped declarations (and 15 headline declarations in `PrintAxioms.lean`) depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); post-build `git status` empty.
- **Module kernel replay:** All 10 declaration-bearing modules replayed cleanly with `leanchecker`; root `ModularSchanuel` confirmed empty.
- **Six independent full-export checker runs (`350` requested constants, `66,548` export records, export SHA-256 `bae1a5fb811a0b2de24ce94f505a3375e5692ecfca9d6c96a1841d3118608b77`, peak export RSS `3,979,224 KiB` / `~3.80 GiB`):** `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, bundled `nanoda` (zero typechecking errors; reported one pretty-printer message `"Unable to print axioms"`), `con-leche --verified`, and `con-ron --verified` — all six export checker runs passed.
- **Three `lake comparator` runs against `comparator/Challenge.lean` (`48` declarations, `3` permitted standard axioms):**
  1. `lake comparator` standard mode — PASS (`Your solution is okay!`).
  2. `lake comparator --paranoid` mode — PASS (`Your solution is okay!`).
  3. `lake comparator` with standalone external `nanoda 0.4.32` — PASS (`Your solution is okay!`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
