/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ModularSchanuel.Defs.Modular
public import ModularSchanuel.Defs.Upstream

@[expose] public section

/-!
# Section 3 Algebraic & Differential Proofs and Non-Vacuity Witnesses

Unconditional pure-Mathlib proofs of:
- Non-vacuity of `OrientedLattice`, `LegendreModel`, and `Theorem11UpstreamHyp`,
- `E₄(τ)³ - E₆(τ)² ≠ 0` for all `τ ∈ ℍ` (from Mathlib's `discriminant_ne_zero`),
- Legendre–Weierstrass identities eqs. (4)–(8) and non-CM `λ` exclusions,
- Lemma 3.1(1) (eq. (9)),
- Lemma 3.1(2) derivatives (eq. (11)) and rational inversion on Mathlib's actual
  `E2`, `E₄`, `E₆`, `jInvariant`.
-/

namespace ModularSchanuel.Proofs

open Complex UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped Manifold

lemma theta_ne_zero : theta ≠ 0 := by
  unfold theta
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero

lemma theta_sq : theta ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
  unfold theta
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Section 3 core algebraic & discriminant identities -/

theorem sec3_E4_cube_sub_E6_sq_ne_zero_proved (τ : UpperHalfPlane) :
    ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 := by
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have heq := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  intro hzero
  rw [hzero, zero_div] at heq
  exact hΔ heq

theorem sec3_nonCM_j_ne_zero_and_1728_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    jInvariant τ ≠ 0 ∧ jInvariant τ ≠ 1728 := by
  have hΔ : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved τ
  have h4 : ModularForm.E₄ τ ≠ 0 := hreg.E₄_ne_zero
  have h6 : ModularForm.E₆ τ ≠ 0 := hreg.E₆_ne_zero
  constructor
  · unfold jInvariant
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h4)) hΔ
  · intro h1728
    unfold jInvariant at h1728
    have hmul : 1728 * ModularForm.E₄ τ ^ 3 = 1728 * (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) :=
      (div_eq_iff hΔ).mp h1728
    have h6sq : ModularForm.E₆ τ ^ 2 = 0 := by
      have : (1728 : ℂ) * ModularForm.E₆ τ ^ 2 = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact h6 (pow_eq_zero_iff (by norm_num) |>.mp h6sq)

theorem sec3_legendre_weierstrass_transform_proved (lam x y : ℂ) :
    (y / 2) ^ 2 = (x + (lam + 1) / 3) * (x + (lam + 1) / 3 - 1) * (x + (lam + 1) / 3 - lam) ↔
      y ^ 2 = 4 * x ^ 3 - legendreG2 lam * x - legendreG3 lam := by
  unfold legendreG2 legendreG3
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

theorem sec3_legendre_discriminant_and_j_proved (lam : ℂ) :
    legendreDelta lam = 16 * lam ^ 2 * (1 - lam) ^ 2 ∧
      (lam ≠ 0 → lam ≠ 1 → weierstrassJ (legendreG2 lam) (legendreG3 lam) = legendreJ lam) := by
  have hΔ : legendreDelta lam = 16 * lam ^ 2 * (1 - lam) ^ 2 := by
    unfold legendreDelta legendreG2 legendreG3
    ring
  refine ⟨hΔ, fun h0 h1 => ?_⟩
  unfold weierstrassJ legendreJ
  have hden : lam ^ 2 * (1 - lam) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1.symm))
  have hΔ' : legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2 = 16 * lam ^ 2 * (1 - lam) ^ 2 := hΔ
  rw [hΔ']
  unfold legendreG2
  field_simp [hden]
  ring

theorem sec3_legendre_exclusions_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (M : LegendreModel τ) :
    M.lam ≠ -1 ∧ M.lam ≠ (1 / 2 : ℂ) ∧ M.lam ≠ 2 ∧ M.lam ^ 2 - M.lam + 1 ≠ 0 ∧
      legendreG2 M.lam ≠ 0 ∧ legendreG3 M.lam ≠ 0 ∧ legendreDelta M.lam ≠ 0 := by
  have ⟨hj0, hj1728⟩ := sec3_nonCM_j_ne_zero_and_1728_proved τ hreg
  have hΔ_eq := (sec3_legendre_discriminant_and_j_proved M.lam).1
  have hΔ_ne : legendreDelta M.lam ≠ 0 := by
    rw [hΔ_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 M.lam_ne_zero))
      (pow_ne_zero 2 (sub_ne_zero.mpr M.lam_ne_one.symm))
  have hj_w : weierstrassJ (legendreG2 M.lam) (legendreG3 M.lam) = jInvariant τ := by
    rw [(sec3_legendre_discriminant_and_j_proved M.lam).2 M.lam_ne_zero M.lam_ne_one, M.j_eq]
  have hg2_ne : legendreG2 M.lam ≠ 0 := by
    intro hg2
    apply hj0
    rw [← hj_w]
    unfold weierstrassJ
    rw [hg2]
    simp
  have hg3_ne : legendreG3 M.lam ≠ 0 := by
    intro hg3
    apply hj1728
    rw [← hj_w]
    unfold weierstrassJ
    rw [hg3]
    have hg23 : legendreG2 M.lam ^ 3 ≠ 0 := pow_ne_zero 3 hg2_ne
    field_simp [hg23]
    ring
  have hquad : M.lam ^ 2 - M.lam + 1 ≠ 0 := by
    intro hq
    apply hg2_ne
    unfold legendreG2
    rw [hq, mul_zero]
  have hm1 : M.lam ≠ -1 := by
    intro h; apply hg3_ne; unfold legendreG3; rw [h]; ring
  have hhalf : M.lam ≠ (1 / 2 : ℂ) := by
    intro h; apply hg3_ne; unfold legendreG3; rw [h]; ring
  have h2 : M.lam ≠ 2 := by
    intro h; apply hg3_ne; unfold legendreG3; rw [h]; ring
  exact ⟨hm1, hhalf, h2, hquad, hg2_ne, hg3_ne, hΔ_ne⟩

theorem sec3_period_matrix_det_proved {τ : UpperHalfPlane} (L : OrientedLattice τ) :
    (periodMatrix L).det = theta ∧ (periodMatrix L).det ≠ 0 := by
  have hdet : (periodMatrix L).det = theta := by
    rw [Matrix.det_fin_two]
    simp only [periodMatrix, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination L.legendre_rel
  exact ⟨hdet, hdet.symm ▸ theta_ne_zero⟩

theorem lemma_3_1_part1_proved {τ : UpperHalfPlane} (L : OrientedLattice τ) :
    EisensteinSeries.E2 τ = 3 * L.ω₁ * L.η₁ / (Real.pi : ℂ) ^ 2 ∧
      EisensteinSeries.E2 τ = -12 * (L.ω₁ * L.η₁ / theta ^ 2) ∧
      ModularForm.E₄ τ = 12 * L.g₂ * (L.ω₁ / theta) ^ 4 ∧
      ModularForm.E₆ τ = -216 * L.g₃ * (L.ω₁ / theta) ^ 6 := by
  have hω : L.ω₁ ≠ 0 := L.ω₁_ne_zero
  have hθ : theta ≠ 0 := theta_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hE2_theta : EisensteinSeries.E2 τ = -12 * (L.ω₁ * L.η₁ / theta ^ 2) := by
    rw [L.η₁_homog]
    field_simp [hω, hθ]
  have hE2_pi : EisensteinSeries.E2 τ = 3 * L.ω₁ * L.η₁ / (Real.pi : ℂ) ^ 2 := by
    rw [hE2_theta, theta_sq]
    field_simp [hpi]
    ring
  have hE4 : ModularForm.E₄ τ = 12 * L.g₂ * (L.ω₁ / theta) ^ 4 := by
    rw [L.g₂_homog]
    field_simp [hω, hθ]
  have hE6 : ModularForm.E₆ τ = -216 * L.g₃ * (L.ω₁ / theta) ^ 6 := by
    rw [L.g₃_homog]
    field_simp [hω, hθ]
  exact ⟨hE2_pi, hE2_theta, hE4, hE6⟩

/-! ## Non-vacuity witnesses -/

theorem nonvac_oriented_lattice_proved (τ : UpperHalfPlane) :
    Nonempty (OrientedLattice τ) := by
  let η₁ := -(1 / 12 : ℂ) * theta ^ 2 * EisensteinSeries.E2 τ
  refine ⟨{
    ω₁ := 1
    ω₂ := (τ : ℂ)
    η₁ := η₁
    η₂ := η₁ * (τ : ℂ) - theta
    g₂ := (1 / 12 : ℂ) * theta ^ 4 * ModularForm.E₄ τ
    g₃ := -(1 / 216 : ℂ) * theta ^ 6 * ModularForm.E₆ τ
    ω₁_ne_zero := one_ne_zero
    ratio_eq := by simp
    legendre_rel := by ring
    g₂_homog := by simp
    g₃_homog := by simp
    η₁_homog := by simp [η₁]
  }⟩

theorem nonvac_legendre_model_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    Nonempty (LegendreModel τ) := by
  open Polynomial in
  have hΔ : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved τ
  have ⟨hj0, hj1728⟩ := sec3_nonCM_j_ne_zero_and_1728_proved τ hreg
  -- Construct degree-6 polynomial `256 (X² - X + 1)³ - j(τ) X² (1 - X)²` over `ℂ`
  let P : Polynomial ℂ :=
    C (256 : ℂ) * (X ^ 2 - X + 1) ^ 3 - C (jInvariant τ) * (X ^ 2 * (1 - X) ^ 2)
  have hcoeff6 : P.coeff 6 = 256 := by
    dsimp [P]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h1 : ((X ^ 2 - X + 1 : Polynomial ℂ) ^ 3).coeff 6 = 1 := by
      have hexp : (X ^ 2 - X + 1 : Polynomial ℂ) ^ 3 =
          X ^ 6 - C 3 * X ^ 5 + C 6 * X ^ 4 - C 7 * X ^ 3 + C 6 * X ^ 2 - C 3 * X + 1 := by
        simp only [map_ofNat]; ring
      rw [hexp]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h2 : (X ^ 2 * (1 - X) ^ 2 : Polynomial ℂ).coeff 6 = 0 := by
      have hexp : (X ^ 2 * (1 - X) ^ 2 : Polynomial ℂ) = X ^ 4 - C 2 * X ^ 3 + X ^ 2 := by
        simp only [map_ofNat]; ring
      rw [hexp]
      simp [Polynomial.coeff_X_pow]
    rw [h1, h2]
    ring
  have hdeg : (0 : WithBot ℕ) < P.degree := by
    have h6le : (6 : WithBot ℕ) ≤ P.degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hcoeff6]; norm_num)
    exact lt_of_lt_of_le (by decide) h6le
  obtain ⟨lam, hroot⟩ := Complex.exists_root hdeg
  have hPeval : 256 * (lam ^ 2 - lam + 1) ^ 3 - jInvariant τ * lam ^ 2 * (1 - lam) ^ 2 = 0 := by
    have h0 : P.eval lam = 0 := hroot
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at h0
    linear_combination h0
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h] at hPeval; norm_num at hPeval
  have hlam1 : lam ≠ 1 := by
    intro h; rw [h] at hPeval; norm_num at hPeval
  have hden : lam ^ 2 * (1 - lam) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hlam0) (pow_ne_zero 2 (sub_ne_zero.mpr hlam1.symm))
  have hj_eq : legendreJ lam = jInvariant τ := by
    unfold legendreJ
    rw [div_eq_iff hden]
    linear_combination hPeval
  have hΔ_lam_eq := (sec3_legendre_discriminant_and_j_proved lam).1
  have hΔ_lam_ne : legendreDelta lam ≠ 0 := by
    rw [hΔ_lam_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam0))
      (pow_ne_zero 2 (sub_ne_zero.mpr hlam1.symm))
  have hj_w : weierstrassJ (legendreG2 lam) (legendreG3 lam) = jInvariant τ := by
    rw [(sec3_legendre_discriminant_and_j_proved lam).2 hlam0 hlam1, hj_eq]
  have hg2_ne : legendreG2 lam ≠ 0 := by
    intro h; apply hj0; rw [← hj_w]; unfold weierstrassJ; rw [h]; simp
  have hg3_ne : legendreG3 lam ≠ 0 := by
    intro h; apply hj1728; rw [← hj_w]; unfold weierstrassJ; rw [h]
    have hg23 : legendreG2 lam ^ 3 ≠ 0 := pow_ne_zero 3 hg2_ne
    field_simp [hg23]
    ring
  -- Find `ω₁` solving `ω₁^4 = A` and `ω₁^6 = B` using `A^3 = B^2`
  let A : ℂ := ((1 / 12 : ℂ) * theta ^ 4 * ModularForm.E₄ τ) / legendreG2 lam
  let B : ℂ := (-(1 / 216 : ℂ) * theta ^ 6 * ModularForm.E₆ τ) / legendreG3 lam
  have hA_ne : A ≠ 0 := by
    dsimp [A]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 theta_ne_zero)) hreg.E₄_ne_zero)
      hg2_ne
  have hB_ne : B ≠ 0 := by
    dsimp [B]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 theta_ne_zero)) hreg.E₆_ne_zero)
      hg3_ne
  have hA3_B2 : A ^ 3 = B ^ 2 := by
    have hj_cross : 1728 * legendreG2 lam ^ 3 * (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) =
        1728 * ModularForm.E₄ τ ^ 3 * (legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2) := by
      have h1 : 1728 * legendreG2 lam ^ 3 / (legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2) =
          1728 * ModularForm.E₄ τ ^ 3 / (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) := hj_w
      have hΔ_l : legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2 ≠ 0 := hΔ_lam_ne
      exact (div_eq_div_iff hΔ_l hΔ).mp h1
    have hrel : legendreG2 lam ^ 3 * ModularForm.E₆ τ ^ 2 =
        27 * legendreG3 lam ^ 2 * ModularForm.E₄ τ ^ 3 := by
      have : (1728 : ℂ) * (legendreG2 lam ^ 3 * ModularForm.E₆ τ ^ 2 -
          27 * legendreG3 lam ^ 2 * ModularForm.E₄ τ ^ 3) = 0 := by
        linear_combination -hj_cross
      have := (mul_eq_zero.mp this).resolve_left (by norm_num)
      linear_combination this
    dsimp [A, B]
    field_simp [hg2_ne, hg3_ne]
    linear_combination -1728 * theta ^ 12 * hrel
  let w : ℂ := B / A
  have hw2 : w ^ 2 = A := by
    dsimp [w]
    rw [div_pow, ← hA3_B2]
    field_simp [hA_ne]
  have hw3 : w ^ 3 = B := by
    dsimp [w]
    rw [div_pow, hA3_B2]
    field_simp [hB_ne]
  let Q : Polynomial ℂ := X ^ 2 - C w
  have hQdeg : (0 : WithBot ℕ) < Q.degree := by
    have h2 : Q.degree = (2 : WithBot ℕ) := by
      dsimp [Q]
      exact Polynomial.degree_X_pow_sub_C (by norm_num) w
    rw [h2]
    decide
  obtain ⟨ω₁, hω₁root⟩ := Complex.exists_root hQdeg
  have hω₁_sq : ω₁ ^ 2 = w := by
    have h0 : Q.eval ω₁ = 0 := hω₁root
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
    linear_combination h0
  have hω₁_pow4 : ω₁ ^ 4 = A := by
    calc ω₁ ^ 4 = (ω₁ ^ 2) ^ 2 := by ring
      _ = w ^ 2 := by rw [hω₁_sq]
      _ = A := hw2
  have hω₁_pow6 : ω₁ ^ 6 = B := by
    calc ω₁ ^ 6 = (ω₁ ^ 2) ^ 3 := by ring
      _ = w ^ 3 := by rw [hω₁_sq]
      _ = B := hw3
  have hω₁_ne : ω₁ ≠ 0 := by
    intro h
    rw [h] at hω₁_pow4
    exact hA_ne (by simpa using hω₁_pow4.symm)
  let η₁ : ℂ := ω₁⁻¹ * (-(1 / 12 : ℂ) * theta ^ 2 * EisensteinSeries.E2 τ)
  refine ⟨{
    ω₁ := ω₁
    ω₂ := ω₁ * (τ : ℂ)
    η₁ := η₁
    η₂ := (η₁ * (ω₁ * (τ : ℂ)) - theta) / ω₁
    g₂ := legendreG2 lam
    g₃ := legendreG3 lam
    ω₁_ne_zero := hω₁_ne
    ratio_eq := by field_simp [hω₁_ne]
    legendre_rel := by field_simp [hω₁_ne]; ring
    g₂_homog := by
      have : legendreG2 lam * ω₁ ^ 4 = (1 / 12 : ℂ) * theta ^ 4 * ModularForm.E₄ τ := by
        rw [hω₁_pow4]; dsimp [A]; field_simp [hg2_ne]
      rw [inv_pow, eq_comm, mul_comm, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 4 hω₁_ne)]
      exact this.symm
    g₃_homog := by
      have : legendreG3 lam * ω₁ ^ 6 = -(1 / 216 : ℂ) * theta ^ 6 * ModularForm.E₆ τ := by
        rw [hω₁_pow6]; dsimp [B]; field_simp [hg3_ne]
      rw [inv_pow, eq_comm, mul_comm, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 6 hω₁_ne)]
      exact this.symm
    η₁_homog := rfl
    lam := lam
    lam_ne_zero := hlam0
    lam_ne_one := hlam1
    j_eq := hj_eq
    g₂_legendre := rfl
    g₃_legendre := rfl
  }⟩

/-! ## Lemma 3.1(2): Exact derivatives and rational inversion on Mathlib's `E2`, `E₄`, `E₆` -/

private lemma mdiff_E₄ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.E₄ : ℍ → ℂ) :=
  ModularForm.E₄.holo'

private lemma mdiff_E₆ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.E₆ : ℍ → ℂ) :=
  ModularForm.E₆.holo'

private lemma mdiff_denom :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) :=
  (mdiff_E₄.pow 3).sub (mdiff_E₆.pow 2)

private lemma mdiff_jInvariant : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jInvariant := by
  intro z
  have hnum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ => (1728 : ℂ) * ModularForm.E₄ w ^ 3) z :=
    mdifferentiableAt_const.mul ((mdiff_E₄ z).pow 3)
  have hden : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun w : ℍ => ModularForm.E₄ w ^ 3 - ModularForm.E₆ w ^ 2) z := mdiff_denom z
  exact hnum.div hden (sec3_E4_cube_sub_E6_sq_ne_zero_proved z)

private lemma normalizedDeriv_j_eq (z : ℍ) :
    Derivative.normalizedDerivOfComplex jInvariant z =
      -1728 * ModularForm.E₄ z ^ 2 * ModularForm.E₆ z /
        (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := by
  have hΔ : ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved z
  have hprod : jInvariant * ((ModularForm.E₄ : ℍ → ℂ) ^ 3 - (ModularForm.E₆ : ℍ → ℂ) ^ 2) =
      (1728 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 3) := by
    funext w
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    unfold jInvariant
    exact div_mul_cancel₀ _ (sec3_E4_cube_sub_E6_sq_ne_zero_proved w)
  have hDprod := congr_fun (congr_arg Derivative.normalizedDerivOfComplex hprod) z
  have hL := congr_fun (Derivative.normalizedDerivOfComplex_mul jInvariant
    ((ModularForm.E₄ : ℍ → ℂ) ^ 3 - (ModularForm.E₆ : ℍ → ℂ) ^ 2) mdiff_jInvariant mdiff_denom) z
  have hR := congr_fun (Derivative.normalizedDerivOfComplex_smul (1728 : ℂ)
    ((ModularForm.E₄ : ℍ → ℂ) ^ 3) (mdiff_E₄.pow 3)) z
  have hDden := congr_fun (Derivative.normalizedDerivOfComplex_sub
    ((ModularForm.E₄ : ℍ → ℂ) ^ 3) ((ModularForm.E₆ : ℍ → ℂ) ^ 2)
    (mdiff_E₄.pow 3) (mdiff_E₆.pow 2)) z
  have hDE4_3 := congr_fun (Derivative.normalizedDerivOfComplex_pow (ModularForm.E₄ : ℍ → ℂ) 3 mdiff_E₄) z
  have hDE6_2 := congr_fun (Derivative.normalizedDerivOfComplex_pow (ModularForm.E₆ : ℍ → ℂ) 2 mdiff_E₆) z
  have hDE4 := congr_fun normalizedDerivOfComplex_E₄ z
  have hDE6 := congr_fun normalizedDerivOfComplex_E₆ z
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
    Pi.natCast_apply, smul_eq_mul] at hL hR hDden hDE4_3 hDE6_2 hDE4 hDE6
  rw [hL, hR, hDden, hDE4_3, hDE6_2, hDE4, hDE6] at hDprod
  have hjz : jInvariant z =
      1728 * ModularForm.E₄ z ^ 3 / (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := rfl
  rw [hjz] at hDprod
  rw [eq_div_iff hΔ]
  apply mul_right_cancel₀ hΔ
  field_simp [hΔ] at hDprod
  linear_combination hDprod / 6

private lemma normalizedDeriv_D_j_eq (z : ℍ) :
    Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex jInvariant) z =
      -1728 * ModularForm.E₄ z *
        ((1 / 6 : ℂ) * EisensteinSeries.E2 z * ModularForm.E₄ z * ModularForm.E₆ z -
          (1 / 2 : ℂ) * ModularForm.E₄ z ^ 3 - (2 / 3 : ℂ) * ModularForm.E₆ z ^ 2) /
        (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := by
  have hΔ : ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved z
  have hDj_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Derivative.normalizedDerivOfComplex jInvariant) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable mdiff_jInvariant
  have hprod : Derivative.normalizedDerivOfComplex jInvariant *
        ((ModularForm.E₄ : ℍ → ℂ) ^ 3 - (ModularForm.E₆ : ℍ → ℂ) ^ 2) =
      (-1728 : ℂ) • ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ)) := by
    funext w
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    rw [normalizedDeriv_j_eq w, div_mul_cancel₀ _ (sec3_E4_cube_sub_E6_sq_ne_zero_proved w)]
    ring
  have hDprod := congr_fun (congr_arg Derivative.normalizedDerivOfComplex hprod) z
  have hL := congr_fun (Derivative.normalizedDerivOfComplex_mul
    (Derivative.normalizedDerivOfComplex jInvariant)
    ((ModularForm.E₄ : ℍ → ℂ) ^ 3 - (ModularForm.E₆ : ℍ → ℂ) ^ 2) hDj_mdiff mdiff_denom) z
  have hR := congr_fun (Derivative.normalizedDerivOfComplex_smul (-1728 : ℂ)
    ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * (ModularForm.E₆ : ℍ → ℂ)) ((mdiff_E₄.pow 2).mul mdiff_E₆)) z
  have hRmul := congr_fun (Derivative.normalizedDerivOfComplex_mul
    ((ModularForm.E₄ : ℍ → ℂ) ^ 2) (ModularForm.E₆ : ℍ → ℂ) (mdiff_E₄.pow 2) mdiff_E₆) z
  have hDden := congr_fun (Derivative.normalizedDerivOfComplex_sub
    ((ModularForm.E₄ : ℍ → ℂ) ^ 3) ((ModularForm.E₆ : ℍ → ℂ) ^ 2)
    (mdiff_E₄.pow 3) (mdiff_E₆.pow 2)) z
  have hDE4_2 := congr_fun (Derivative.normalizedDerivOfComplex_pow (ModularForm.E₄ : ℍ → ℂ) 2 mdiff_E₄) z
  have hDE4_3 := congr_fun (Derivative.normalizedDerivOfComplex_pow (ModularForm.E₄ : ℍ → ℂ) 3 mdiff_E₄) z
  have hDE6_2 := congr_fun (Derivative.normalizedDerivOfComplex_pow (ModularForm.E₆ : ℍ → ℂ) 2 mdiff_E₆) z
  have hDE4 := congr_fun normalizedDerivOfComplex_E₄ z
  have hDE6 := congr_fun normalizedDerivOfComplex_E₆ z
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
    Pi.natCast_apply, smul_eq_mul] at hL hR hRmul hDden hDE4_2 hDE4_3 hDE6_2 hDE4 hDE6
  rw [hL, hR, hRmul, hDden, hDE4_2, hDE4_3, hDE6_2, hDE4, hDE6, normalizedDeriv_j_eq z] at hDprod
  rw [eq_div_iff hΔ]
  apply mul_right_cancel₀ hΔ
  field_simp [hΔ] at hDprod
  linear_combination hDprod / 6

theorem lemma_3_1_part2_derivatives_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    jDeriv τ = theta * jLogDeriv τ ∧
      jDeriv2 τ = theta ^ 2 * jLogDeriv2 τ ∧
      jLogDeriv τ = -(ModularForm.E₆ τ / ModularForm.E₄ τ) * jInvariant τ ∧
      jLogDeriv τ ≠ 0 ∧
      jLogDeriv2 τ =
        (1 / 6 : ℂ) * EisensteinSeries.E2 τ * jLogDeriv τ +
          (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
            jLogDeriv τ ^ 2 := by
  have hθ : theta ≠ 0 := theta_ne_zero
  have hΔ : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved τ
  have h4 : ModularForm.E₄ τ ≠ 0 := hreg.E₄_ne_zero
  have h6 : ModularForm.E₆ τ ≠ 0 := hreg.E₆_ne_zero
  have ⟨hj0, hj1728⟩ := sec3_nonCM_j_ne_zero_and_1728_proved τ hreg
  have hjDeriv_eq : jDeriv τ = theta * jLogDeriv τ := by
    unfold jDeriv jLogDeriv Derivative.normalizedDerivOfComplex theta
    field_simp [hθ]
  have hjDeriv2_eq : jDeriv2 τ = theta ^ 2 * jLogDeriv2 τ := by
    have hev : (Derivative.normalizedDerivOfComplex jInvariant ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (τ : ℂ)]
        (fun z : ℂ => theta⁻¹ * deriv (jInvariant ∘ UpperHalfPlane.ofComplex) z) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp only [Function.comp_apply, Derivative.normalizedDerivOfComplex, theta]
      have hcoe : ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = z := by
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      rw [hcoe]
    have hderiv_eq : deriv (Derivative.normalizedDerivOfComplex jInvariant ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
        theta⁻¹ * jDeriv2 τ := by
      rw [hev.deriv_eq, deriv_const_mul_field]
      rfl
    unfold jLogDeriv2 Derivative.normalizedDerivOfComplex
    change jDeriv2 τ = theta ^ 2 * (theta⁻¹ *
      deriv (Derivative.normalizedDerivOfComplex jInvariant ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
    rw [hderiv_eq]
    field_simp [hθ]
  have hDj_eq : jLogDeriv τ = -(ModularForm.E₆ τ / ModularForm.E₄ τ) * jInvariant τ := by
    unfold jLogDeriv
    rw [normalizedDeriv_j_eq τ]
    unfold jInvariant
    field_simp [h4, hΔ]
  have hDj_ne : jLogDeriv τ ≠ 0 := by
    rw [hDj_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero h6 h4)) hj0
  have hD2j_eq : jLogDeriv2 τ =
      (1 / 6 : ℂ) * EisensteinSeries.E2 τ * jLogDeriv τ +
        (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
          jLogDeriv τ ^ 2 := by
    unfold jLogDeriv2 jLogDeriv
    rw [normalizedDeriv_D_j_eq τ, normalizedDeriv_j_eq τ]
    unfold jInvariant
    have hj_sub : 1728 * ModularForm.E₄ τ ^ 3 / (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) - 1728 ≠ 0 :=
      sub_ne_zero.mpr hj1728
    field_simp [hΔ, h4, h6, hj0, hj_sub]
    ring
  exact ⟨hjDeriv_eq, hjDeriv2_eq, hDj_eq, hDj_ne, hD2j_eq⟩

theorem lemma_3_1_part2_rational_inversion_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    ModularForm.E₄ τ = jLogDeriv τ ^ 2 / (jInvariant τ * (jInvariant τ - 1728)) ∧
      ModularForm.E₆ τ = -(jLogDeriv τ / jInvariant τ) * ModularForm.E₄ τ ∧
      EisensteinSeries.E2 τ =
        (6 / jLogDeriv τ) *
          (jLogDeriv2 τ -
            (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
              jLogDeriv τ ^ 2) := by
  have hΔ : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved τ
  have h4 : ModularForm.E₄ τ ≠ 0 := hreg.E₄_ne_zero
  have h6 : ModularForm.E₆ τ ≠ 0 := hreg.E₆_ne_zero
  have ⟨hj0, hj1728⟩ := sec3_nonCM_j_ne_zero_and_1728_proved τ hreg
  have ⟨_, _, hDj_eq, hDj_ne, hD2j_eq⟩ := lemma_3_1_part2_derivatives_proved τ hreg
  have hj_sub : jInvariant τ - 1728 ≠ 0 := sub_ne_zero.mpr hj1728
  have hE4 : ModularForm.E₄ τ = jLogDeriv τ ^ 2 / (jInvariant τ * (jInvariant τ - 1728)) := by
    rw [hDj_eq]
    unfold jInvariant at hj0 hj_sub ⊢
    field_simp [h4, h6, hΔ, hj0, hj_sub]
    ring
  have hE6 : ModularForm.E₆ τ = -(jLogDeriv τ / jInvariant τ) * ModularForm.E₄ τ := by
    rw [hDj_eq]
    field_simp [h4, hj0]
  have hE2 : EisensteinSeries.E2 τ =
      (6 / jLogDeriv τ) *
        (jLogDeriv2 τ -
          (7 * jInvariant τ - 6912) / (6 * jInvariant τ * (jInvariant τ - 1728)) *
            jLogDeriv τ ^ 2) := by
    rw [hD2j_eq]
    field_simp [hDj_ne]
    ring
  exact ⟨hE4, hE6, hE2⟩

end ModularSchanuel.Proofs
