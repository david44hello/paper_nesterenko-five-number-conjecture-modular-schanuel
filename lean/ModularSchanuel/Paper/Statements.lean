/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Basic
public import ModularSchanuel.Defs.Transcendence
public import ModularSchanuel.Defs.Modular
public import ModularSchanuel.Defs.GroupH
public import ModularSchanuel.Defs.Upstream
public import ModularSchanuel.Proofs.Section3Legendre
public import ModularSchanuel.Proofs.Section3Fields
public import ModularSchanuel.Proofs.Section43Combinatorics
public import ModularSchanuel.Proofs.GroupHLemma41
public import ModularSchanuel.Proofs.Corollaries

@[expose] public section

/-!
# Paper Statements

Lean statements for the pure-Mathlib algebraic, differential, group-theoretic,
linear-algebraic, combinatorial, and transcendence-degree core of
*Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six
with pi*, together with transparent conditional reductions for Theorem 1.1 and
Corollaries 5.1–5.5.

Unformalized analytic, monodromic, and arithmetic-geometric layers (including
all unrefereed `[OAI-Mon26, OAI-Sch26]` sheet/frame/orbit constructions) are
tracked explicitly in `CLAIM_MAP.tsv` rather than hidden inside wrapper structures.
-/

namespace ModularSchanuel

/-! ## Non-vacuity witnesses for structure hypotheses -/

/-- Non-vacuity: every `τ ∈ ℍ` admits an `OrientedLattice τ` (namely `Λ_τ = ℤ + ℤτ`). -/
theorem nonvac_oriented_lattice (τ : UpperHalfPlane) :
    Nonempty (OrientedLattice τ) :=
  Proofs.nonvac_oriented_lattice_proved τ

/-- Non-vacuity: every `τ ∈ ℍ` with `NonCMRegularity τ` admits a `LegendreModel τ`. -/
theorem nonvac_legendre_model (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    Nonempty (LegendreModel τ) :=
  Proofs.nonvac_legendre_model_proved τ hreg

/-! ## Section 3: Legendre normalization, quasi-periods, and field equivalences -/

/-- Section 3: `E₄(τ)³ - E₆(τ)² = 1728 Δ(τ) ≠ 0` for every `τ ∈ ℍ`. -/
theorem sec3_E4_cube_sub_E6_sq_ne_zero (τ : UpperHalfPlane) :
    ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
  Proofs.sec3_E4_cube_sub_E6_sq_ne_zero_proved τ

/-- Section 3: `NonCMRegularity τ` implies `j(τ) ≠ 0` and `j(τ) ≠ 1728`. -/
theorem sec3_nonCM_j_ne_zero_and_1728 (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    jInvariant τ ≠ 0 ∧ jInvariant τ ≠ 1728 :=
  Proofs.sec3_nonCM_j_ne_zero_and_1728_proved τ hreg

/-- Section 3, eq. (5): Algebraic equivalence between the Legendre curve
`Y² = X(X - 1)(X - λ)` and the short Weierstrass curve `y² = 4x³ - g₂(λ)x - g₃(λ)`
under `X = x + (λ + 1)/3` and `Y = y/2`. -/
theorem sec3_legendre_weierstrass_transform (lam x y : ℂ) :
    (y / 2) ^ 2 = (x + (lam + 1) / 3) * (x + (lam + 1) / 3 - 1) * (x + (lam + 1) / 3 - lam) ↔
      y ^ 2 = 4 * x ^ 3 - legendreG2 lam * x - legendreG3 lam :=
  Proofs.sec3_legendre_weierstrass_transform_proved lam x y

/-- Section 3, eqs. (4) & (6): Discriminant `Δ(λ) = 16 λ² (1 - λ)²` and `j`-invariant
identity `weierstrassJ (g₂(λ)) (g₃(λ)) = legendreJ λ`. -/
theorem sec3_legendre_discriminant_and_j (lam : ℂ) :
    legendreDelta lam = 16 * lam ^ 2 * (1 - lam) ^ 2 ∧
      (lam ≠ 0 → lam ≠ 1 → weierstrassJ (legendreG2 lam) (legendreG3 lam) = legendreJ lam) :=
  Proofs.sec3_legendre_discriminant_and_j_proved lam

/-- Section 3: For `j(τ) ∉ {0, 1728}`, a Legendre parameter `λ` excludes
`{-1, 1/2, 2, e^{±πi/3}}`, hence `g₂(λ) ≠ 0`, `g₃(λ) ≠ 0`, `Δ(λ) ≠ 0`. -/
theorem sec3_legendre_exclusions (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (M : LegendreModel τ) :
    M.lam ≠ -1 ∧ M.lam ≠ (1 / 2 : ℂ) ∧ M.lam ≠ 2 ∧ M.lam ^ 2 - M.lam + 1 ≠ 0 ∧
      legendreG2 M.lam ≠ 0 ∧ legendreG3 M.lam ≠ 0 ∧ legendreDelta M.lam ≠ 0 :=
  Proofs.sec3_legendre_exclusions_proved τ hreg M

/-- Section 3, eqs. (7) & (8): `det P_E = η₁ω₂ - η₂ω₁ = θ ≠ 0`. -/
theorem sec3_period_matrix_det {τ : UpperHalfPlane} (L : OrientedLattice τ) :
    (periodMatrix L).det = theta ∧ (periodMatrix L).det ≠ 0 :=
  Proofs.sec3_period_matrix_det_proved L

/-- Lemma 3.1(1), eq. (9) (homogeneity step): Exact Eisenstein–Weierstrass identities
for every `OrientedLattice τ` (given the classical normalized-lattice Fourier formulas
encoded in `OrientedLattice`). -/
theorem lemma_3_1_part1 {τ : UpperHalfPlane} (L : OrientedLattice τ) :
    EisensteinSeries.E2 τ = 3 * L.ω₁ * L.η₁ / (Real.pi : ℂ) ^ 2 ∧
      EisensteinSeries.E2 τ = -12 * (L.ω₁ * L.η₁ / theta ^ 2) ∧
      ModularForm.E₄ τ = 12 * L.g₂ * (L.ω₁ / theta) ^ 4 ∧
      ModularForm.E₆ τ = -216 * L.g₃ * (L.ω₁ / theta) ^ 6 :=
  Proofs.lemma_3_1_part1_proved L

/-- Lemma 3.1(2), eq. (11): Exact derivative formulas for `Dj` and `D²j` on Mathlib's
`E2`, `E₄`, `E₆`, together with `j' = θ Dj` and `j'' = θ² D²j`. -/
theorem lemma_3_1_part2_derivatives (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    jDeriv τ = theta * jLogDeriv τ ∧
      jDeriv2 τ = theta ^ 2 * jLogDeriv2 τ ∧
      jLogDeriv τ = -(ModularForm.E₆ τ / ModularForm.E₄ τ) * jInvariant τ ∧
      jLogDeriv τ ≠ 0 ∧
      jLogDeriv2 τ =
        (1 / 6 : ℂ) * EisensteinSeries.E2 τ * jLogDeriv τ +
          (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
            jLogDeriv τ ^ 2 :=
  Proofs.lemma_3_1_part2_derivatives_proved τ hreg

/-- Lemma 3.1(2): Rational expressions for `E₄(τ)`, `E₆(τ)`, `E₂(τ)` in terms of
`j(τ)`, `Dj(τ)`, `D²j(τ)`. -/
theorem lemma_3_1_part2_rational_inversion (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    ModularForm.E₄ τ = jLogDeriv τ ^ 2 / (jInvariant τ * (jInvariant τ - 1728)) ∧
      ModularForm.E₆ τ = -(jLogDeriv τ / jInvariant τ) * ModularForm.E₄ τ ∧
      EisensteinSeries.E2 τ =
        (6 / jLogDeriv τ) *
          (jLogDeriv2 τ -
            (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
              jLogDeriv τ ^ 2) :=
  Proofs.lemma_3_1_part2_rational_inversion_proved τ hreg

/-- Lemma 3.1(2), eq. (10): Exact field equality
`ℚ̄(π, E₂(τ), E₄(τ), E₆(τ)) = ℚ̄(π, j(τ), j'(τ), j''(τ))`. -/
theorem lemma_3_1_part2_field_eq (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} =
      QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} :=
  Proofs.lemma_3_1_part2_field_eq_proved τ hreg

/-- Lemma 3.1(3): Identical algebraic closures in `ℂ` and identical transcendence degrees
for `F₁`, `F₂`, `F₃` on a Legendre model `E_λ`. -/
theorem lemma_3_1_part3_legendre (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (M : LegendreModel τ) :
    algClosureInC (QbarAdjoin (gensF1 M)) = algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      algClosureInC (QbarAdjoin (gensF2 τ)) = algClosureInC (QbarAdjoin (gensF3 τ)) ∧
      trdegQbar (gensF1 M) = trdegQbar (gensF2 τ) ∧
      trdegQbar (gensF2 τ) = trdegQbar (gensF3 τ) :=
  Proofs.lemma_3_1_part3_legendre_proved τ hreg M

/-- Lemma 3.1(3) (final sentence): Identical algebraic closures and transcendence degrees
for any short Weierstrass model with `g₂, g₃` algebraic over `ℚ(j(τ))`. -/
theorem lemma_3_1_part3_general_weierstrass (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (L : OrientedLattice τ) (halg : IsAlgOverQJ L) :
    algClosureInC (QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) =
        algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      algClosureInC (QbarAdjoin {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) =
        algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} =
        trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} = trdegQbar (gensF2 τ) :=
  Proofs.lemma_3_1_part3_general_weierstrass_proved τ hreg L halg

/-- Remark 3.2: For any oriented lattice scaling with `g₂, g₃` adjoined,
`trdeg_{ℚ̄} ℚ̄(g₂, g₃, q, ω₁, ω₂, η₁, η₂) ≥ trdeg_{ℚ̄} F₂` (and hence `≥ 5` whenever
`trdeg_{ℚ̄} F₂ ≥ 5`). -/
theorem remark_3_2_arbitrary_scaling (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (L : OrientedLattice τ) :
    trdegQbar (gensF2 τ) ≤ trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      ((5 : Cardinal) ≤ trdegQbar (gensF2 τ) →
        (5 : Cardinal) ≤ trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) :=
  Proofs.remark_3_2_arbitrary_scaling_proved τ hreg L

/-! ## Section 4: Group `H`, Lemma 4.1, Proposition 4.2 core, and §4.3 combinatorics -/

/-- Section 4.1: The matrix action `g ↦ [[det a, b], [0, 1]]` of `H(F)` on `V_tor`
is a multiplicative homomorphism. -/
theorem sec4_1_torus_action_hom {F : Type*} [Field F] (g g' : GroupH F) :
    torusMatrix (g * g') = torusMatrix g * torusMatrix g' ∧
      torusMatrix (1 : GroupH F) = 1 :=
  Proofs.sec4_1_torus_action_hom_proved g g'

/-- Section 4.1: Exact discrepancy formula `c(w)⁻¹ σ(w) = (P_E⁻¹ T, (z - log q) / θ)`. -/
theorem sec4_1_discrepancy_formula (cE T : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (logq z : ℂ) (hdet : cE.det.val = theta) :
    (⟨cE, logq⟩ : GroupH ℂ)⁻¹ * ⟨T, z⟩ = ⟨cE⁻¹ * T, (z - logq) / theta⟩ :=
  Proofs.sec4_1_discrepancy_formula_proved cE T logq z hdet

/-- Section 4.1, eq. (12): Exact dimension `N_d = dim_F A_d = choose(d + 5, 5)`. -/
theorem sec4_1_Ad_finrank (F : Type*) [Field F] (d : ℕ) :
    Module.finrank F (PolySpaceAd F d) = Nat.choose (d + 5) 5 :=
  Proofs.sec4_1_Ad_finrank_proved F d

/-- Section 4.1: Zero defining ideal `I_d = 0` — over any infinite field `F`, evaluation
of polynomials on `H(F)` is injective. -/
theorem sec4_1_zero_defining_ideal {F : Type*} [Field F] [Infinite F]
    (P : MvPolynomial (Fin 5) F) (hvan : ∀ g : GroupH F, evalAtH g P = 0) :
    P = 0 :=
  Proofs.sec4_1_zero_defining_ideal_proved P hvan

/-- Section 4.1: Left translation identity `(e₀ ∘ L_g)(P) = P(g⁻¹)`. -/
theorem sec4_1_leftTranslate_evalAtOne {F : Type*} [Field F]
    (g : GroupH F) (P : GroupH F → F) :
    evalAtOne (leftTranslate g P) = P g⁻¹ :=
  Proofs.sec4_1_leftTranslate_evalAtOne_proved g P

/-- Section 4.3, Step 3(3): For any Zariski-dense subgroup `Γ ≤ H(F)` (i.e., only the
zero polynomial vanishes on `Γ`), the orbit covectors `{e₀ ∘ L_g : g ∈ Γ}` span the
entire dual space `A_d^∨`. -/
theorem sec4_3_orbit_dual_span_top {F : Type*} [Field F] (d : ℕ)
    (Γ : Subgroup (GroupH F))
    (hdense : ∀ P : MvPolynomial (Fin 5) F, (∀ g ∈ Γ, evalAtH g P = 0) → P = 0) :
    Submodule.span F ((fun g : GroupH F => evalLinear F d g⁻¹) '' (Γ : Set (GroupH F))) = ⊤ :=
  Proofs.sec4_3_orbit_dual_span_top_proved d Γ hdense

/-- Lemma 4.1 (key step): Over any characteristic-0 field `F`, `SL₂(F)` is perfect. -/
theorem lemma_4_1_sl2_perfect (F : Type*) [Field F] [CharZero F] :
    commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
  Proofs.lemma_4_1_sl2_perfect_proved F

/-- Lemma 4.1 (Surjection criterion for `GL₂ ⋉_det Gₐ`, geometric/field-point form):
Over any characteristic-0 field `F` (in particular an algebraic closure `F̄`), any
subgroup `G ≤ H(F)` whose projections `pr₁ : G → GL₂(F)` and `pr₂ : G → (Gₘ ⋉ Gₐ)(F)`
are surjective equals all of `H(F)`. -/
theorem lemma_4_1_surjection {F : Type*} [Field F] [CharZero F] (G : Subgroup (GroupH F))
    (h1 : Function.Surjective ((pr1 F).comp G.subtype))
    (h2 : Function.Surjective ((pr2 F).comp G.subtype)) :
    G = ⊤ :=
  Proofs.lemma_4_1_surjection_proved G h1 h2

/-- Section 4.2, Case 2A (conditional arithmetic contradiction): Given `G₂ ≤ H(F)`
with surjective `pr₁, pr₂` and the period-orbit bound `G₂ = ⊤ → trdeg ≥ 5` on
`{ω₁, ω₂, η₁, η₂, θ, θτ}`, Lemma 4.1 plus `trdeg ≤ 4` yields a contradiction. -/
theorem sec4_2_case_2A_conditional_contradiction {τ : UpperHalfPlane} (L : OrientedLattice τ)
    {F : Type*} [Field F] [CharZero F] (G₂ : Subgroup (GroupH F))
    (h1 : Function.Surjective ((pr1 F).comp G₂.subtype))
    (h2 : Function.Surjective ((pr2 F).comp G₂.subtype))
    (hbound : G₂ = ⊤ →
      (5 : Cardinal) ≤ trdegQbar {L.ω₁, L.ω₂, L.η₁, L.η₂, theta, theta * (τ : ℂ)}) :
    False :=
  Proofs.sec4_2_case_2A_conditional_contradiction_proved L G₂ h1 h2 hbound

/-- Proposition 4.2 (Case 1 Lie-algebra step): Powers of `U₀, U₁` and spanning of
`sl₂(F) = ker(trace)` by the unipotent Lie generators and their bracket. -/
theorem prop_4_2_unipotent_sl2_span (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    let E : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![0, 0]]
    let Fmat : Matrix (Fin 2) (Fin 2) F := ![![0, 0], ![1, 0]]
    legendreU0 F ^ m = ![![1, 2 * (m : F)], ![0, 1]] ∧
      legendreU1 F ^ m = ![![1, 0], ![-2 * (m : F), 1]] ∧
      Submodule.span F ({E, Fmat, E * Fmat - Fmat * E} : Set (Matrix (Fin 2) (Fin 2) F)) =
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) :=
  Proofs.prop_4_2_unipotent_sl2_span_proved F m

/-- Proposition 4.2 (Kummer step): If `‖q_x‖ < 1` and `q_k → q_x`, then `q_k` is not a
root of unity for all sufficiently large `k`. -/
theorem prop_4_2_q_not_root_of_unity (q_x : ℂ) (q_seq : ℕ → ℂ)
    (hq : ‖q_x‖ < 1) (htend : Filter.Tendsto q_seq Filter.atTop (nhds q_x)) :
    ∀ᶠ k in Filter.atTop, ∀ N : ℕ, 1 ≤ N → q_seq k ^ N ≠ 1 :=
  Proofs.prop_4_2_q_not_root_of_unity_proved q_x q_seq hq htend

/-- Proposition 4.2 (surjection reduction): Whenever `pr₁(G_{2,k}) = GL₂` and
`pr₂(G_{2,k}) = Gₘ ⋉ Gₐ` hold eventually, Lemma 4.1 yields `G_{2,k} = H` eventually. -/
theorem prop_4_2_surjection_reduction {F : Type*} [Field F] [CharZero F]
    (G2k : ℕ → Subgroup (GroupH F))
    (h1 : ∀ᶠ k in Filter.atTop, Function.Surjective ((pr1 F).comp (G2k k).subtype))
    (h2 : ∀ᶠ k in Filter.atTop, Function.Surjective ((pr2 F).comp (G2k k).subtype)) :
    ∀ᶠ k in Filter.atTop, G2k k = ⊤ :=
  Proofs.prop_4_2_surjection_reduction_proved G2k h1 h2

/-- Section 4.3, Step 1: Existence of valid exponents `(α, β₋, β₊)` and positive integers
`(L₀, d)` satisfying `L₀ d - L₀⁵ > ((3 - η₀) / η₀) d`. -/
theorem sec4_3_step1_exponents (γ α₀ η₀ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hη0 : 0 < η₀) (hη1 : η₀ < 1) :
    (∃ α β_minus β_plus : ℝ,
      α₀ < α ∧ α < 1 ∧
      max γ (max (7 / 10 : ℝ) ((1 + α) / 2)) < β_minus ∧
      β_minus < β_plus ∧ β_plus < 1) ∧
    (∃ L₀ d : ℕ, 1 ≤ L₀ ∧ 1 ≤ d ∧
      (3 - η₀) / η₀ < (L₀ : ℝ) ∧
      (L₀ : ℝ) ^ 5 / ((L₀ : ℝ) - (3 - η₀) / η₀) < (d : ℝ) ∧
      ((3 - η₀) / η₀) * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5) :=
  Proofs.sec4_3_step1_exponents_proved γ α₀ η₀ hγ0 hγ1 hα0 hα1 hη0 hη1

/-- Section 4.3, Step 3(3): Packet-degree and dyadic-exponent inequalities for
`m = ⌊ε log₂ k⌋` (`2^m ≤ k^ε`, `2^m ≥ (1/2) k^ε`, and `2^{m r²} ≤ k^{ε r²}`). -/
theorem sec4_3_step3_packet_exponents (ε : ℝ) (hε : 0 < ε) (r : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    let m : ℕ := Nat.floor (ε * Real.log (k : ℝ) / Real.log 2)
    ((2 : ℝ) ^ m ≤ (k : ℝ) ^ ε) ∧
      ((1 / 2 : ℝ) * (k : ℝ) ^ ε < (2 : ℝ) ^ m) ∧
      ((2 : ℝ) ^ (m * r ^ 2) ≤ (k : ℝ) ^ (ε * (r : ℝ) ^ 2)) :=
  Proofs.sec4_3_step3_packet_exponents_proved ε hε r k hk

/-- Section 4.3, Step 4: Exact hockey-stick identity
`∑_{j=1}^{n₀} choose(j + 3, 4) = choose(n₀ + 4, 5)`. -/
theorem sec4_3_step4_hockey_stick (n₀ : ℕ) :
    ∑ j ∈ Finset.Icc 1 n₀, Nat.choose (j + 3) 4 = Nat.choose (n₀ + 4) 5 :=
  Proofs.sec4_3_step4_hockey_stick_proved n₀

/-- Section 4.3, Step 4: Jet-codimension monotonicity `choose(j - 1 + d_W, d_W) ≤ choose(j + 3, 4)`
for `d_W ≤ 4` and `j ≥ 1`. -/
theorem sec4_3_step4_dim_mono (d_W j : ℕ) (hdW : d_W ≤ 4) (hj : 1 ≤ j) :
    Nat.choose (j - 1 + d_W) d_W ≤ Nat.choose (j + 3) 4 :=
  Proofs.sec4_3_step4_dim_mono_proved d_W j hdW hj

/-- Section 4.3, Step 4: Exact factorwise ratio bound
`choose(L₀ d + 4, 5) / choose(d + 5, 5) ≤ L₀⁵` for `L₀ ≥ 1, d ≥ 1`. -/
theorem sec4_3_step4_factor_bound (L₀ d : ℕ) (hL : 1 ≤ L₀) (hd : 1 ≤ d) :
    Nat.choose (L₀ * d + 4) 5 ≤ L₀ ^ 5 * Nat.choose (d + 5) 5 ∧
      (Nat.choose (L₀ * d + 4) 5 : ℝ) / (Nat.choose (d + 5) 5 : ℝ) ≤ (L₀ : ℝ) ^ 5 :=
  Proofs.sec4_3_step4_factor_bound_proved L₀ d hL hd

/-- Section 4.3, Step 4 (rank-nullity jet codimension): For any `F`-linear jet map
`J : A_d →ₗ[F] W` into a truncated jet space of dimension `≤ choose(j - 1 + d_W, d_W)`,
`dim(ker J) + choose(j - 1 + d_W, d_W) ≥ choose(d + 5, 5)`. -/
theorem sec4_3_step4_jet_kernel_codim {F : Type*} [Field F] {W : Type*}
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    (d d_W j : ℕ) (J : PolySpaceAd F d →ₗ[F] W)
    (hW : Module.finrank F W ≤ Nat.choose (j - 1 + d_W) d_W) :
    Nat.choose (d + 5) 5 ≤ Module.finrank F (LinearMap.ker J) + Nat.choose (j - 1 + d_W) d_W :=
  Proofs.sec4_3_step4_jet_kernel_codim_of d d_W j (Proofs.sec4_1_Ad_finrank_proved F d) J hW

/-- Section 4.3, Step 4: Mean-jet-order contradiction under `d_W ≤ 4`, stated directly
for actual linear jet maps `J k j : A_d →ₗ[F] W j` with separate jet-dimension and
mean-order upper-bound hypotheses. -/
theorem sec4_3_step4_mean_order_contradiction {F : Type*} [Field F]
    {W : ℕ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)]
    [∀ j, Module.Finite F (W j)]
    (η₀ : ℝ) (hη0 : 0 < η₀) (hη1 : η₀ < 1)
    (d_W L₀ d : ℕ) (hdW : d_W ≤ 4) (hL : 1 ≤ L₀) (hd : 1 ≤ d)
    (hgap : ((3 - η₀) / η₀) * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5)
    (J : ℕ → (j : ℕ) → PolySpaceAd F d →ₗ[F] W j)
    (hW : ∀ j, 1 ≤ j → j ≤ L₀ * d → Module.finrank F (W j) ≤ Nat.choose (j - 1 + d_W) d_W) :
    ¬ (∀ ε > 0, ∀ᶠ k in Filter.atTop,
        ((∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j)) : ℕ) : ℝ) /
            (Nat.choose (d + 5) 5 : ℝ) ≤
          ((3 - η₀) / η₀) * (d : ℝ) + ε) :=
  Proofs.sec4_3_step4_mean_order_contradiction_of η₀ hη0 hη1 d_W L₀ d hdW hL hd
    (Proofs.sec4_1_Ad_finrank_proved F d) hgap J hW

/-- Theorem 1.1, eq. (1) (conditional reduction from `F₁`): For non-CM `τ` with
`NonCMRegularity τ` and Legendre model `M`, `trdeg_{ℚ̄} F₁ ≥ 5` implies eq. (1). -/
theorem theorem_1_1_eq1_of_F1 (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M)) :
    (5 : Cardinal) ≤ trdegQbar (gensF2 τ) :=
  Proofs.theorem_1_1_eq1_of_F1_proved τ _hncm hreg M hF1

/-- Theorem 1.1, eq. (2) (conditional reduction from `F₁`): For non-CM `τ` with
`NonCMRegularity τ` and Legendre model `M`, `trdeg_{ℚ̄} F₁ ≥ 5` implies eq. (2). -/
theorem theorem_1_1_eq2_of_F1 (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M)) :
    (5 : Cardinal) ≤ trdegQbar (gensF3 τ) :=
  Proofs.theorem_1_1_eq2_of_F1_proved τ _hncm hreg M hF1

/-- Theorem 1.1, eq. (3) (conditional reduction from `F₁`): Geometric period formulation
for any short Weierstrass model with `g₂, g₃` algebraic over `ℚ(j(τ))`. -/
theorem theorem_1_1_eq3_of_F1 (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M))
    (L : OrientedLattice τ) (halg : IsAlgOverQJ L) :
    trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} =
        trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      (5 : Cardinal) ≤ trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} :=
  Proofs.theorem_1_1_eq3_of_F1_proved τ _hncm hreg M hF1 L halg

/-! ## Section 5: Five arithmetic consequences (conditional implications from Theorem 1.1) -/

/-- Corollary 5.1 (Part A): Five-fold algebraic independence at every non-CM algebraic `τ`
(implied by Theorem 1.1 eq. (1)). -/
theorem cor_5_1_alg_tau (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hτ : (τ : ℂ) ∈ Qbar)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![nome τ, (Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ] ∧
      AlgIndepQbar ![nome τ, (Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ] :=
  Proofs.cor_5_1_alg_tau_proved τ _hncm hreg hτ hmain

/-- Corollary 5.1 (Part B): Transcendence of `π E₂(τ)` and of the quasi-period ratio `η₂/η₁`
at every non-CM algebraic `τ` (settling Sebbar's Conjecture 12.1; implied by Theorem 1.1). -/
theorem cor_5_1_quasi_period_ratio (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hτ : (τ : ℂ) ∈ Qbar)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ))
    (L : OrientedLattice τ) :
    EisensteinSeries.E2 τ ≠ 0 ∧
      ((Real.pi : ℂ) * EisensteinSeries.E2 τ) ∉ Qbar ∧
      L.η₁ ≠ 0 ∧
      L.η₂ / L.η₁ = (τ : ℂ) - 6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ) ∧
      L.η₂ / L.η₁ ∉ Qbar :=
  Proofs.cor_5_1_quasi_period_ratio_proved τ _hncm hreg hτ hmain L

/-- Corollary 5.2 (non-CM step): An algebraic nome `q = e^{2πiτ} ∈ ℚ̄` forces `τ` to be non-CM
via source-level Gel'fond–Schneider (`[Gel34, Sch35]`). -/
theorem cor_5_2_alg_q_nonCM (hGS : GelfondSchneiderHyp) (τ : UpperHalfPlane)
    (hq : nome τ ∈ Qbar) :
    IsNonCM τ :=
  Proofs.cor_5_2_alg_q_nonCM_proved hGS τ hq

/-- Corollary 5.2: Five-fold algebraic independence for every algebraic nome `q = e^{2πiτ} ∈ ℚ̄`
with `log q := 2πiτ = θ τ` (implied by Theorem 1.1 + source-level Gel'fond–Schneider). -/
theorem cor_5_2_alg_q (hGS : GelfondSchneiderHyp) (τ : UpperHalfPlane)
    (hq : nome τ ∈ Qbar)
    (hreg : IsNonCM τ → NonCMRegularity τ)
    (hmain : IsNonCM τ → (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ] ∧
      AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        jInvariant τ, jDeriv τ, jDeriv2 τ] ∧
      AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        jInvariant τ, jLogDeriv τ, jLogDeriv2 τ] :=
  Proofs.cor_5_2_alg_q_proved hGS τ hq hreg hmain

/-- Corollary 5.3: Algebraic independence of the Tate nome `q` from the four periods and
quasi-periods `(ω₁, ω₂, η₁, η₂)` of a non-CM elliptic curve `E/ℚ̄` (implied by Theorem 1.1). -/
theorem cor_5_3_tate_nome (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (L : OrientedLattice τ) (hQ : IsOverQbar L)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂] ∧
      Transcendental (QbarAdjoin {L.ω₁, L.ω₂, L.η₁, L.η₂}) (nome τ) :=
  Proofs.cor_5_3_tate_nome_proved τ _hncm hreg L hQ hmain

/-- Corollary 5.4(1): One-point Modular Schanuel Conjecture with Derivatives (MSCD)
(implied by Theorem 1.1). -/
theorem cor_5_4_part1_mscd (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (3 : Cardinal) ≤ trdegQbar {(τ : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} :=
  Proofs.cor_5_4_part1_mscd_proved τ _hncm hreg hmain

/-- Corollary 5.4(2): Nesterenko's (2001) five-number conjecture (implied by Theorem 1.1). -/
theorem cor_5_4_part2_nesterenko_five (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (4 : Cardinal) ≤
      trdegQbar {(τ : ℂ), nome τ, EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} :=
  Proofs.cor_5_4_part2_nesterenko_five_proved τ _hncm hmain

/-- Corollary 5.4(3): Sebbar's arbitrary-lattice conjecture (without requiring `g₂, g₃`
algebraic over `ℚ(j(τ))`; implied by Theorem 1.1). -/
theorem cor_5_4_part3_sebbar_arbitrary_lattice (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (L : OrientedLattice τ)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (4 : Cardinal) ≤ trdegQbar (latticeField L) :=
  Proofs.cor_5_4_part3_sebbar_arbitrary_lattice_proved τ _hncm hreg L hmain

/-- Corollary 5.5(1): Every zero `ρ ∈ ℍ` of `E₂` is non-CM (via separate source-level
CM model existence, `[BW25, eq. (3.5)]`, and `[Chu76]`). -/
theorem cor_5_5_part1_e2_zero_nonCM (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (ρ : UpperHalfPlane) (hzero : EisensteinSeries.E2 ρ = 0) :
    IsNonCM ρ :=
  Proofs.cor_5_5_part1_e2_zero_nonCM_proved hmod hBW hChu ρ hzero

/-- Corollary 5.5(2): Five-fold algebraic independence at every zero `ρ` of `E₂`,
transcendence of `ρ`, and exact sharpness `trdeg_{ℚ̄} L_{Λ_ρ} = 4` for `Λ_ρ = ℤ + ℤρ`
(implied by Theorem 1.1 + Part 1). -/
theorem cor_5_5_part2_e2_zero_indep_and_sharpness (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (ρ : UpperHalfPlane) (hzero : EisensteinSeries.E2 ρ = 0)
    (hreg : IsNonCM ρ → NonCMRegularity ρ)
    (hmain : IsNonCM ρ → (5 : Cardinal) ≤ trdegQbar (gensF2 ρ)) :
    AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), ModularForm.E₄ ρ, ModularForm.E₆ ρ] ∧
      jDeriv2 ρ =
        (7 * jInvariant ρ - 6912) / (6 * jInvariant ρ * (jInvariant ρ - 1728)) * jDeriv ρ ^ 2 ∧
      AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), jInvariant ρ, jDeriv ρ] ∧
      (ρ : ℂ) ∉ Qbar ∧
      (∀ L : OrientedLattice ρ, L.ω₁ = 1 → trdegQbar (latticeField L) = 4) :=
  Proofs.cor_5_5_part2_e2_zero_indep_and_sharpness_proved hmod hBW hChu ρ hzero hreg hmain

/-- Corollary 5.5(3): No algebraic `τ ∈ ℚ̄ ∩ ℍ` admits a rational quasi-period ratio
`[η₁ : η₂] ∈ P¹(ℚ)` (settling Sebbar's Conjecture 3.2; `SL₂(ℤ)` reduction via Mathlib's
`E2_slash_action`, implied by Theorem 1.1 + Part 1). -/
theorem cor_5_5_part3_rational_quasi_period_ratio (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (τ : UpperHalfPlane) (L : OrientedLattice τ) (c₀ d₀ : ℤ)
    (hcd : c₀ ≠ 0 ∨ d₀ ≠ 0)
    (hrel : (d₀ : ℂ) * L.η₁ + (c₀ : ℂ) * L.η₂ = 0)
    (hreg : ∀ ρ : UpperHalfPlane, IsNonCM ρ → NonCMRegularity ρ)
    (hmain : ∀ ρ : UpperHalfPlane, IsNonCM ρ → (5 : Cardinal) ≤ trdegQbar (gensF2 ρ)) :
    (τ : ℂ) ∉ Qbar :=
  Proofs.cor_5_5_part3_rational_quasi_period_ratio_proved hmod hBW hChu τ L c₀ d₀ hcd hrel hreg hmain

end ModularSchanuel
