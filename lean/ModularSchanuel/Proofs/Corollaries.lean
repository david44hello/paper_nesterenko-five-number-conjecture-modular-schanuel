/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import ModularSchanuel.Defs.Upstream
public import ModularSchanuel.Proofs.GroupHLemma41
public import ModularSchanuel.Proofs.Section3Fields

@[expose] public section

/-!
# Section 4.2 (Case 2A) and Section 5 Proofs: Corollaries 5.1–5.5

Pure-Mathlib proofs of:
- `C11` (`sec4_2_case_2A_conditional_contradiction_proved`),
- `C17a` (`cor_5_1_alg_tau_proved`), `C17b` (`cor_5_1_quasi_period_ratio_proved`),
- `C18a` (`cor_5_2_alg_q_nonCM_proved`), `C18b` (`cor_5_2_alg_q_proved`),
- `C19` (`cor_5_3_tate_nome_proved`),
- `C20a` (`cor_5_4_part1_mscd_proved`), `C20b` (`cor_5_4_part2_nesterenko_five_proved`),
  `C20c` (`cor_5_4_part3_sebbar_arbitrary_lattice_proved`),
- `C21a` (`cor_5_5_part1_e2_zero_nonCM_proved`),
  `C21b` (`cor_5_5_part2_e2_zero_indep_and_sharpness_proved`),
  `C21c` (`cor_5_5_part3_rational_quasi_period_ratio_proved`).
-/

namespace ModularSchanuel.Proofs

open Complex UpperHalfPlane ModularForm EisensteinSeries
open scoped Cardinal

/-! ### Reusable algebraic-independence and `Qbar` helpers -/

private lemma intCast_mem_Qbar (n : ℤ) : (n : ℂ) ∈ Qbar := by
  have h : ((n : ℚ) : ℂ) ∈ Qbar := ratCast_mem_Qbar (n : ℚ)
  simp

private lemma natCast_mem_Qbar (n : ℕ) : (n : ℂ) ∈ Qbar := by
  have h : ((n : ℚ) : ℂ) ∈ Qbar := ratCast_mem_Qbar (n : ℚ)
  simp

private lemma mem_Qbar_of_isCM (τ : UpperHalfPlane) (hcm : IsCM τ) : (τ : ℂ) ∈ Qbar := by
  rcases hcm with ⟨A, B, C, _hA, hC, hquad⟩
  rw [Qbar, mem_algebraicClosure_iff]
  refine ⟨Polynomial.C (C : ℚ) * Polynomial.X ^ 2 + Polynomial.C (B : ℚ) * Polynomial.X +
      Polynomial.C (A : ℚ), ?_, ?_⟩
  · intro h0
    have h2 := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, mul_one, add_zero,
      Polynomial.coeff_zero, OfNat.ofNat_ne_zero] at h2
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [h12, ↓reduceIte, mul_zero, add_zero] at h2
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hC)
    exact hC0 h2
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    linear_combination hquad

private lemma QbarAdjoin_insert_of_mem_Qbar {S : Set ℂ} {x : ℂ} (hx : x ∈ Qbar) :
    QbarAdjoin (insert x S) = QbarAdjoin S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hyS
    · exact mem_QbarAdjoin_of_mem_Qbar hx
    · exact mem_QbarAdjoin_of_mem hyS
  · exact IntermediateField.adjoin.mono Qbar _ _ (Set.subset_insert x S)

private lemma trdegQbar_le_of_adjoin_le {S₁ S₂ : Set ℂ} (h : QbarAdjoin S₁ ≤ QbarAdjoin S₂) :
    trdegQbar S₁ ≤ trdegQbar S₂ :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

private lemma trdegQbar_eq_of_adjoin_eq {S₁ S₂ : Set ℂ} (h : QbarAdjoin S₁ = QbarAdjoin S₂) :
    trdegQbar S₁ = trdegQbar S₂ :=
  le_antisymm (trdegQbar_le_of_adjoin_le (le_of_eq h)) (trdegQbar_le_of_adjoin_le (le_of_eq h.symm))

private lemma range_vec5 (a b c d e : ℂ) :
    Set.range ![a, b, c, d, e] = {a, b, c, d, e} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private lemma card_four_le (a b c d : ℂ) : #({a, b, c, d} : Set ℂ) ≤ (4 : Cardinal) := by
  have hsub : ({a, b, c, d} : Set ℂ) = Set.range ![a, b, c, d] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    tauto
  rw [hsub]
  exact Cardinal.mk_range_le.trans (by simp)

private lemma card_five_le (a b c d e : ℂ) : #({a, b, c, d, e} : Set ℂ) ≤ (5 : Cardinal) := by
  rw [← range_vec5]
  exact Cardinal.mk_range_le.trans (by simp)

private lemma algIndepQbar_of_trdeg_ge_card {n : ℕ} (v : Fin n → ℂ)
    (h : (n : Cardinal) ≤ trdegQbar (Set.range v)) :
    AlgIndepQbar v := by
  let F := QbarAdjoin (Set.range v)
  let x : Fin n → F := fun i => ⟨v i, mem_QbarAdjoin_of_mem ⟨i, rfl⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range x)) F := by
    constructor
    intro ⟨y, hy⟩
    have hy_alg : IsAlgebraic (Algebra.adjoin Qbar (Set.range v)) y :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := Qbar) (s := Set.range v)).mp
        (isAlgebraic_of_mem hy)
    obtain ⟨p, hp0, hpeval⟩ := hy_alg
    have hmem_sub : ∀ z, z ∈ Algebra.adjoin Qbar (Set.range v) →
        ∃ hz : z ∈ F, (⟨z, hz⟩ : F) ∈ Algebra.adjoin Qbar (Set.range x) := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        exact ⟨mem_QbarAdjoin_of_mem ⟨i, rfl⟩, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      · intro r
        exact ⟨F.algebraMap_mem r, (Algebra.adjoin Qbar (Set.range x)).algebraMap_mem r⟩
      · rintro u w _ _ ⟨hu1, hu2⟩ ⟨hw1, hw2⟩
        exact ⟨add_mem hu1 hw1, add_mem hu2 hw2⟩
      · rintro u w _ _ ⟨hu1, hu2⟩ ⟨hw1, hw2⟩
        exact ⟨mul_mem hu1 hw1, mul_mem hu2 hw2⟩
    let g : Algebra.adjoin Qbar (Set.range v) →+* Algebra.adjoin Qbar (Set.range x) :=
      { toFun := fun a => ⟨⟨a.1, (hmem_sub a.1 a.2).1⟩, (hmem_sub a.1 a.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map g, ?_, ?_⟩
    · intro h0
      apply hp0
      ext k
      have hk := congr_arg (fun q : Polynomial (Algebra.adjoin Qbar (Set.range x)) => ((q.coeff k).1).1) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      have hk' : ((p.coeff k) : ℂ) = 0 := by simpa [g] using hk
      simpa using hk'
    · apply Subtype.ext
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (IntermediateField.val F).toRingHom.comp
          ((algebraMap (Algebra.adjoin Qbar (Set.range x)) F).comp g) =
          algebraMap (Algebra.adjoin Qbar (Set.range v)) ℂ := rfl
      have hval := Polynomial.hom_eval₂ p
        ((algebraMap (Algebra.adjoin Qbar (Set.range x)) F).comp g)
        (IntermediateField.val F).toRingHom ⟨y, hy⟩
      change (IntermediateField.val F).toRingHom
        (Polynomial.eval₂ ((algebraMap (Algebra.adjoin Qbar (Set.range x)) F).comp g) ⟨y, hy⟩ p) = 0
      rw [hval, hcomp]
      simpa [Polynomial.aeval_def] using hpeval
  have : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range x)) F := halg
  have hle : #(Fin n) ≤ Algebra.trdeg Qbar F := by simpa using h
  have htb : IsTranscendenceBasis Qbar x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar x hle
  have hinj : Function.Injective (F.val : F →ₐ[Qbar] ℂ) := Subtype.val_injective
  have hind : AlgebraicIndependent Qbar (F.val ∘ x) := htb.1.map' hinj
  exact hind

private lemma not_mem_Qbar_of_algIndepQbar {n : ℕ} {v : Fin n → ℂ} (h : AlgIndepQbar v)
    (i : Fin n) : v i ∉ Qbar := by
  intro hmem
  let c : Qbar := ⟨v i, hmem⟩
  let p : MvPolynomial (Fin n) Qbar := MvPolynomial.X i - MvPolynomial.C c
  have hp0 : MvPolynomial.aeval v p = 0 := by simp [p, c]
  have hp_eq : p = 0 := algebraicIndependent_iff.mp h p hp0
  have hev0 : MvPolynomial.eval (fun _ : Fin n => (0 : Qbar)) p = 0 := by rw [hp_eq, map_zero]
  have hev1 : MvPolynomial.eval (fun _ : Fin n => (1 : Qbar)) p = 0 := by rw [hp_eq, map_zero]
  simp only [p, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, zero_sub] at hev0 hev1
  have h10 : (1 : Qbar) = 0 := by linear_combination hev1 - hev0
  exact one_ne_zero h10

private lemma mul_not_mem_Qbar_of_algIndepQbar {n : ℕ} {v : Fin n → ℂ} (h : AlgIndepQbar v)
    {i j : Fin n} (_hij : i ≠ j) : v i * v j ∉ Qbar := by
  intro hmem
  let c : Qbar := ⟨v i * v j, hmem⟩
  let p : MvPolynomial (Fin n) Qbar := MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.C c
  have hp0 : MvPolynomial.aeval v p = 0 := by simp [p, c]
  have hp_eq : p = 0 := algebraicIndependent_iff.mp h p hp0
  have hev0 : MvPolynomial.eval (fun _ : Fin n => (0 : Qbar)) p = 0 := by rw [hp_eq, map_zero]
  have hev1 : MvPolynomial.eval (fun _ : Fin n => (1 : Qbar)) p = 0 := by rw [hp_eq, map_zero]
  simp only [p, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_zero, mul_one,
    zero_sub] at hev0 hev1
  have h10 : (1 : Qbar) = 0 := by linear_combination hev1 - hev0
  exact one_ne_zero h10

private lemma transcendental_of_trdeg_gt_card {S : Set ℂ} {x : ℂ} {n : ℕ}
    (hcard : #S ≤ (n : Cardinal))
    (htr : ((n + 1 : ℕ) : Cardinal) ≤ trdegQbar (insert x S)) :
    Transcendental (QbarAdjoin S) x := by
  intro halg
  have hle_ac : algClosureInC (QbarAdjoin (insert x S)) ≤ algClosureInC (QbarAdjoin S) := by
    rw [algClosureInC_adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hyS
    · exact halg
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem hyS)
  have htr_le : trdegQbar (insert x S) ≤ trdegQbar S := trdeg_le_of_algClosureInC_le hle_ac
  have hcontra : ((n + 1 : ℕ) : Cardinal) ≤ (n : Cardinal) :=
    htr.trans (htr_le.trans ((trdegQbar_le_cardinalMk S).trans hcard))
  have hnat : n + 1 ≤ n := by exact_mod_cast hcontra
  omega

/-! ### C11: Section 4.2, Case 2A conditional contradiction -/

/-- Proof of `C11` (`sec4_2_case_2A_conditional_contradiction`). -/
theorem sec4_2_case_2A_conditional_contradiction_proved {τ : UpperHalfPlane} (L : OrientedLattice τ)
    {F : Type*} [Field F] [CharZero F] (G₂ : Subgroup (GroupH F))
    (h1 : Function.Surjective ((pr1 F).comp G₂.subtype))
    (h2 : Function.Surjective ((pr2 F).comp G₂.subtype))
    (hbound : G₂ = ⊤ →
      (5 : Cardinal) ≤ trdegQbar {L.ω₁, L.ω₂, L.η₁, L.η₂, theta, theta * (τ : ℂ)}) :
    False := by
  have htop : G₂ = ⊤ := lemma_4_1_surjection_proved G₂ h1 h2
  have h5 : (5 : Cardinal) ≤ trdegQbar {L.ω₁, L.ω₂, L.η₁, L.η₂, theta, theta * (τ : ℂ)} :=
    hbound htop
  set S4 : Set ℂ := {L.ω₁, L.ω₂, L.η₁, L.η₂}
  have hω₁ : L.ω₁ ∈ QbarAdjoin S4 := mem_QbarAdjoin_of_mem (by simp [S4])
  have hω₂ : L.ω₂ ∈ QbarAdjoin S4 := mem_QbarAdjoin_of_mem (by simp [S4])
  have hη₁ : L.η₁ ∈ QbarAdjoin S4 := mem_QbarAdjoin_of_mem (by simp [S4])
  have hη₂ : L.η₂ ∈ QbarAdjoin S4 := mem_QbarAdjoin_of_mem (by simp [S4])
  have hθ : theta ∈ QbarAdjoin S4 := by
    rw [← L.legendre_rel]
    exact sub_mem (mul_mem hη₁ hω₂) (mul_mem hη₂ hω₁)
  have hθτ : theta * (τ : ℂ) ∈ QbarAdjoin S4 := by
    rw [← L.ratio_eq]
    exact mul_mem hθ (div_mem hω₂ hω₁)
  have hle : QbarAdjoin {L.ω₁, L.ω₂, L.η₁, L.η₂, theta, theta * (τ : ℂ)} ≤ QbarAdjoin S4 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hω₁
    · exact hω₂
    · exact hη₁
    · exact hη₂
    · exact hθ
    · exact hθτ
  have hle4 : trdegQbar {L.ω₁, L.ω₂, L.η₁, L.η₂, theta, theta * (τ : ℂ)} ≤ (4 : Cardinal) :=
    (trdegQbar_le_of_adjoin_le hle).trans ((trdegQbar_le_cardinalMk S4).trans (card_four_le _ _ _ _))
  have hcontra : (5 : Cardinal) ≤ (4 : Cardinal) := h5.trans hle4
  have hnat : 5 ≤ 4 := by exact_mod_cast hcontra
  omega

/-! ### C17a & C17b: Corollary 5.1 (Non-CM algebraic `τ` and quasi-period ratio) -/

/-- Proof of `C17a` (`cor_5_1_alg_tau`). -/
theorem cor_5_1_alg_tau_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hτ : (τ : ℂ) ∈ Qbar)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![nome τ, (Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ] ∧
      AlgIndepQbar ![nome τ, (Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ] := by
  have hF2_eq_F3 : QbarAdjoin (gensF2 τ) = QbarAdjoin (gensF3 τ) :=
    QbarAdjoin_gensF2_eq_gensF3 τ hreg
  have heqE : QbarAdjoin (gensF2 τ) =
      QbarAdjoin (Set.range ![nome τ, (Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ]) := by
    rw [range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem_Qbar hτ
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
    · exact IntermediateField.adjoin.mono Qbar _ _ (by intro x hx; simp [gensF2] at hx ⊢; tauto)
  have heqJ : QbarAdjoin (gensF3 τ) =
      QbarAdjoin (Set.range ![nome τ, (Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ]) := by
    rw [range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem_Qbar hτ
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
    · exact IntermediateField.adjoin.mono Qbar _ _ (by intro x hx; simp [gensF3] at hx ⊢; tauto)
  have htrE : (5 : Cardinal) ≤
      trdegQbar (Set.range ![nome τ, (Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ]) := by
    rwa [← trdegQbar_eq_of_adjoin_eq heqE]
  have htrJ : (5 : Cardinal) ≤
      trdegQbar (Set.range ![nome τ, (Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ]) := by
    rwa [← trdegQbar_eq_of_adjoin_eq heqJ, ← trdegQbar_eq_of_adjoin_eq hF2_eq_F3]
  exact ⟨algIndepQbar_of_trdeg_ge_card _ htrE, algIndepQbar_of_trdeg_ge_card _ htrJ⟩

/-- Proof of `C17b` (`cor_5_1_quasi_period_ratio`). -/
theorem cor_5_1_quasi_period_ratio_proved (τ : UpperHalfPlane) (hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hτ : (τ : ℂ) ∈ Qbar)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ))
    (L : OrientedLattice τ) :
    EisensteinSeries.E2 τ ≠ 0 ∧
      ((Real.pi : ℂ) * EisensteinSeries.E2 τ) ∉ Qbar ∧
      L.η₁ ≠ 0 ∧
      L.η₂ / L.η₁ = (τ : ℂ) - 6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ) ∧
      L.η₂ / L.η₁ ∉ Qbar := by
  have hindE := (cor_5_1_alg_tau_proved τ hncm hreg hτ hmain).1
  have hE2_not_Qbar : EisensteinSeries.E2 τ ∉ Qbar :=
    not_mem_Qbar_of_algIndepQbar hindE (2 : Fin 5)
  have hE2_ne : EisensteinSeries.E2 τ ≠ 0 := by
    intro h0; exact hE2_not_Qbar (h0 ▸ Qbar.zero_mem)
  have hpiE2_not_Qbar : (Real.pi : ℂ) * EisensteinSeries.E2 τ ∉ Qbar :=
    mul_not_mem_Qbar_of_algIndepQbar hindE (i := (1 : Fin 5)) (j := (2 : Fin 5)) (by decide)
  have hη₁_ne : L.η₁ ≠ 0 := by
    rw [L.η₁_homog]
    exact mul_ne_zero (inv_ne_zero L.ω₁_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 theta_ne_zero)) hE2_ne)
  have hratio : L.η₂ / L.η₁ = (τ : ℂ) - 6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ) := by
    have hleg := L.legendre_rel
    have hω₂ : L.ω₂ = (τ : ℂ) * L.ω₁ := (div_eq_iff L.ω₁_ne_zero).mp L.ratio_eq
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hω₁ : L.ω₁ ≠ 0 := L.ω₁_ne_zero
    have hE2_id : EisensteinSeries.E2 τ = 3 * L.ω₁ * L.η₁ / (Real.pi : ℂ) ^ 2 :=
      (lemma_3_1_part1_proved L).1
    have h1 : L.η₁ * ((τ : ℂ) * L.ω₁) - L.η₂ * L.ω₁ = theta := by rwa [← hω₂]
    have h2 : L.ω₁ * L.η₁ = (Real.pi : ℂ) ^ 2 * EisensteinSeries.E2 τ / 3 := by
      rw [hE2_id]; field_simp [hpi]
    have h3 : L.η₂ = L.η₁ * (τ : ℂ) - theta / L.ω₁ := by
      field_simp [hω₁]
      linear_combination -h1
    rw [h3, sub_div, mul_div_cancel_left₀ _ hη₁_ne, div_div, h2]
    unfold theta
    field_simp [hpi, hE2_ne]
    ring
  have hratio_not_Qbar : L.η₂ / L.η₁ ∉ Qbar := by
    intro hmem
    rw [hratio] at hmem
    have hdiff : 6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ) ∈ Qbar := by
      have hsub := sub_mem hτ hmem
      have heq : (τ : ℂ) - ((τ : ℂ) - 6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ)) =
          6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ) := by ring
      rwa [heq] at hsub
    have h6I : (6 * Complex.I : ℂ) ∈ Qbar := mul_mem (natCast_mem_Qbar 6) I_mem_Qbar
    have h6I_ne : (6 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hdiv_mem : (Real.pi : ℂ) * EisensteinSeries.E2 τ ∈ Qbar := by
      have hq := div_mem h6I hdiff
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpe_ne : (Real.pi : ℂ) * EisensteinSeries.E2 τ ≠ 0 := mul_ne_zero hpi_ne hE2_ne
      have heq : 6 * Complex.I / (6 * Complex.I / ((Real.pi : ℂ) * EisensteinSeries.E2 τ)) =
          (Real.pi : ℂ) * EisensteinSeries.E2 τ := by
        field_simp [h6I_ne, hpe_ne]
      rwa [heq] at hq
    exact hpiE2_not_Qbar hdiv_mem
  exact ⟨hE2_ne, hpiE2_not_Qbar, hη₁_ne, hratio, hratio_not_Qbar⟩

/-! ### C18a & C18b: Corollary 5.2 (Algebraic nome `q`) -/

/-- Proof of `C18a` (`cor_5_2_alg_q_nonCM`). -/
theorem cor_5_2_alg_q_nonCM_proof_aux (hGS : GelfondSchneiderHyp) (τ : UpperHalfPlane)
    (hq : nome τ ∈ Qbar) :
    IsNonCM τ := by
  intro hcm
  have hτ_Qbar : (τ : ℂ) ∈ Qbar := mem_Qbar_of_isCM τ hcm
  have h2τ_Qbar : 2 * (τ : ℂ) ∈ Qbar := mul_mem (natCast_mem_Qbar 2) hτ_Qbar
  have h2τ_not_Q : ∀ r : ℚ, (r : ℂ) ≠ 2 * (τ : ℂ) := by
    intro r hr
    have him := congrArg Complex.im hr
    simp only [Complex.ratCast_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, UpperHalfPlane.coe_im] at him
    have hpos : 0 < τ.im := τ.2
    linarith
  have hneg1_Qbar : (-1 : ℂ) ∈ Qbar := neg_mem Qbar.one_mem
  have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have htrans := hGS.exp_mul_not_mem_Qbar (-1 : ℂ) (2 * (τ : ℂ)) ((Real.pi : ℂ) * Complex.I)
    hneg1_Qbar (by norm_num) (by norm_num) h2τ_Qbar h2τ_not_Q hexp
  have heq : Complex.exp (2 * (τ : ℂ) * ((Real.pi : ℂ) * Complex.I)) = nome τ := by
    unfold nome theta
    congr 1
    ring
  rw [heq] at htrans
  exact htrans hq

/-- Proof of `C18a` (`cor_5_2_alg_q_nonCM`). -/
theorem cor_5_2_alg_q_nonCM_proved (hGS : GelfondSchneiderHyp) (τ : UpperHalfPlane)
    (hq : nome τ ∈ Qbar) :
    IsNonCM τ :=
  cor_5_2_alg_q_nonCM_proof_aux hGS τ hq

/-- Proof of `C18b` (`cor_5_2_alg_q`). -/
theorem cor_5_2_alg_q_proved (hGS : GelfondSchneiderHyp) (τ : UpperHalfPlane)
    (hq : nome τ ∈ Qbar)
    (hreg : IsNonCM τ → NonCMRegularity τ)
    (hmain : IsNonCM τ → (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ] ∧
      AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        jInvariant τ, jDeriv τ, jDeriv2 τ] ∧
      AlgIndepQbar ![(Real.pi : ℂ), theta * (τ : ℂ),
        jInvariant τ, jLogDeriv τ, jLogDeriv2 τ] := by
  have hncm : IsNonCM τ := cor_5_2_alg_q_nonCM_proved hGS τ hq
  have h5 : (5 : Cardinal) ≤ trdegQbar (gensF2 τ) := hmain hncm
  have hregτ : NonCMRegularity τ := hreg hncm
  have hfeq := lemma_3_1_part2_field_eq_proved τ hregτ
  have hderiv := lemma_3_1_part2_derivatives_proved τ hregτ
  have hd1 : jDeriv τ = theta * jLogDeriv τ := hderiv.1
  have hd2 : jDeriv2 τ = theta ^ 2 * jLogDeriv2 τ := hderiv.2.1
  set vE : Fin 5 → ℂ := ![(Real.pi : ℂ), theta * (τ : ℂ),
    EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ]
  set vJ : Fin 5 → ℂ := ![(Real.pi : ℂ), theta * (τ : ℂ),
    jInvariant τ, jDeriv τ, jDeriv2 τ]
  set vD : Fin 5 → ℂ := ![(Real.pi : ℂ), theta * (τ : ℂ),
    jInvariant τ, jLogDeriv τ, jLogDeriv2 τ]
  have hF2_eq_vE : QbarAdjoin (gensF2 τ) = QbarAdjoin (Set.range vE) := by
    rw [range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem_Qbar hq
      · have hpi : (Real.pi : ℂ) ∈ QbarAdjoin {(Real.pi : ℂ), theta * (τ : ℂ),
            EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} :=
          mem_QbarAdjoin_of_mem (Set.mem_insert _ _)
        have hθτ : theta * (τ : ℂ) ∈ QbarAdjoin {(Real.pi : ℂ), theta * (τ : ℂ),
            EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} :=
          mem_QbarAdjoin_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hdiv : (theta * (τ : ℂ)) / theta ∈ QbarAdjoin {(Real.pi : ℂ), theta * (τ : ℂ),
            EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} :=
          div_mem hθτ (theta_mem_QbarAdjoin_of_pi hpi)
        rwa [mul_div_cancel_left₀ _ theta_ne_zero] at hdiv
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · have hpi : (Real.pi : ℂ) ∈ QbarAdjoin (gensF2 τ) := mem_QbarAdjoin_of_mem (by simp [gensF2])
        have hτ : (τ : ℂ) ∈ QbarAdjoin (gensF2 τ) := mem_QbarAdjoin_of_mem (by simp [gensF2])
        exact mul_mem (theta_mem_QbarAdjoin_of_pi hpi) hτ
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
  have hvE_eq_vJ : QbarAdjoin (Set.range vE) = QbarAdjoin (Set.range vJ) := by
    rw [range_vec5, range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · have hm : EisensteinSeries.E2 τ ∈ QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
          rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
      · have hm : ModularForm.E₄ τ ∈ QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
          rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
      · have hm : ModularForm.E₆ τ ∈ QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
          rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · have hm : jInvariant τ ∈ QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} := by
          rw [hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
      · have hm : jDeriv τ ∈ QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} := by
          rw [hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
      · have hm : jDeriv2 τ ∈ QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} := by
          rw [hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp at hy ⊢; tauto) hm
  have hvJ_eq_vD : QbarAdjoin (Set.range vJ) = QbarAdjoin (Set.range vD) := by
    rw [range_vec5, range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · rw [hd1]
        exact mul_mem (theta_mem_QbarAdjoin_of_pi (mem_QbarAdjoin_of_mem (by simp)))
          (mem_QbarAdjoin_of_mem (by simp))
      · rw [hd2]
        exact mul_mem (pow_mem (theta_mem_QbarAdjoin_of_pi (mem_QbarAdjoin_of_mem (by simp))) 2)
          (mem_QbarAdjoin_of_mem (by simp))
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · have heq : jLogDeriv τ = jDeriv τ / theta := by
          rw [hd1, mul_div_cancel_left₀ _ theta_ne_zero]
        rw [heq]
        exact div_mem (mem_QbarAdjoin_of_mem (by simp))
          (theta_mem_QbarAdjoin_of_pi (mem_QbarAdjoin_of_mem (by simp)))
      · have heq : jLogDeriv2 τ = jDeriv2 τ / theta ^ 2 := by
          rw [hd2, mul_div_cancel_left₀ _ (pow_ne_zero 2 theta_ne_zero)]
        rw [heq]
        exact div_mem (mem_QbarAdjoin_of_mem (by simp))
          (pow_mem (theta_mem_QbarAdjoin_of_pi (mem_QbarAdjoin_of_mem (by simp))) 2)
  have htrE : (5 : Cardinal) ≤ trdegQbar (Set.range vE) := by
    rwa [← trdegQbar_eq_of_adjoin_eq hF2_eq_vE]
  have htrJ : (5 : Cardinal) ≤ trdegQbar (Set.range vJ) := by
    rwa [← trdegQbar_eq_of_adjoin_eq hvE_eq_vJ]
  have htrD : (5 : Cardinal) ≤ trdegQbar (Set.range vD) := by
    rwa [← trdegQbar_eq_of_adjoin_eq hvJ_eq_vD]
  exact ⟨algIndepQbar_of_trdeg_ge_card vE htrE,
    algIndepQbar_of_trdeg_ge_card vJ htrJ,
    algIndepQbar_of_trdeg_ge_card vD htrD⟩

/-! ### C19: Corollary 5.3 (Tate nome of a non-CM elliptic curve over `ℚ̄`) -/

/-- Proof of `C19` (`cor_5_3_tate_nome`). -/
theorem cor_5_3_tate_nome_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (_hreg : NonCMRegularity τ) (L : OrientedLattice τ) (hQ : IsOverQbar L)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    AlgIndepQbar ![nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂] ∧
      Transcendental (QbarAdjoin {L.ω₁, L.ω₂, L.η₁, L.η₂}) (nome τ) := by
  have hle : QbarAdjoin (gensF2 τ) ≤ QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} :=
    gensF2_le_weierstrass_field τ L
  have hdrop : QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} =
      QbarAdjoin {nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} := by
    rw [QbarAdjoin_insert_of_mem_Qbar hQ.1, QbarAdjoin_insert_of_mem_Qbar hQ.2]
  have h5 : (5 : Cardinal) ≤ trdegQbar {nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} := by
    have htr := hmain.trans (trdegQbar_le_of_adjoin_le hle)
    rwa [← trdegQbar_eq_of_adjoin_eq hdrop]
  have h5r : (5 : Cardinal) ≤ trdegQbar (Set.range ![nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂]) := by
    rwa [range_vec5]
  refine ⟨algIndepQbar_of_trdeg_ge_card _ h5r, ?_⟩
  exact transcendental_of_trdeg_gt_card (n := 4) (card_four_le L.ω₁ L.ω₂ L.η₁ L.η₂) h5

/-! ### C20a, C20b, C20c: Corollary 5.4 (MSCD, Nesterenko-5, Sebbar arbitrary-lattice) -/

/-- Proof of `C20a` (`cor_5_4_part1_mscd`). -/
theorem cor_5_4_part1_mscd_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (3 : Cardinal) ≤ trdegQbar {(τ : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
  have h5 : (5 : Cardinal) ≤ trdegQbar (gensF3 τ) := by
    rwa [← trdegQbar_eq_of_adjoin_eq (QbarAdjoin_gensF2_eq_gensF3 τ hreg)]
  set S : Set ℂ := {(τ : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ}
  have hF3_eq : gensF3 τ = insert (nome τ) (insert (Real.pi : ℂ) S) := by
    ext x; simp only [gensF3, S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hF3_eq] at h5
  have hstep1 := trdegQbar_insert_le_add_one (nome τ) (insert (Real.pi : ℂ) S)
  have hstep2 := trdegQbar_insert_le_add_one (Real.pi : ℂ) S
  have hbound : (5 : Cardinal) ≤ trdegQbar S + 2 := by
    calc (5 : Cardinal) ≤ trdegQbar (insert (nome τ) (insert (Real.pi : ℂ) S)) := h5
      _ ≤ trdegQbar (insert (Real.pi : ℂ) S) + 1 := hstep1
      _ ≤ (trdegQbar S + 1) + 1 := add_le_add_left hstep2 1
      _ = trdegQbar S + 2 := by rw [add_assoc]; norm_num
  have hfin : trdegQbar S < ℵ₀ :=
    lt_of_le_of_lt ((trdegQbar_le_cardinalMk S).trans (card_four_le _ _ _ _)) (by simp)
  rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
  rw [hn] at hbound ⊢
  have hnat : 5 ≤ n + 2 := by
    have : ((5 : ℕ) : Cardinal) ≤ ((n + 2 : ℕ) : Cardinal) := by simpa using hbound
    exact_mod_cast this
  exact_mod_cast (show 3 ≤ n by omega)

/-- Proof of `C20b` (`cor_5_4_part2_nesterenko_five`). -/
theorem cor_5_4_part2_nesterenko_five_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (4 : Cardinal) ≤
      trdegQbar {(τ : ℂ), nome τ, EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} := by
  set S : Set ℂ := {(τ : ℂ), nome τ, EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ}
  have hF2_eq : gensF2 τ = insert (Real.pi : ℂ) S := by
    ext x; simp only [gensF2, S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hF2_eq] at hmain
  have hbound : (5 : Cardinal) ≤ trdegQbar S + 1 :=
    hmain.trans (trdegQbar_insert_le_add_one (Real.pi : ℂ) S)
  have hfin : trdegQbar S < ℵ₀ :=
    lt_of_le_of_lt ((trdegQbar_le_cardinalMk S).trans (card_five_le _ _ _ _ _)) (by simp)
  rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
  rw [hn] at hbound ⊢
  have hnat : 5 ≤ n + 1 := by
    have : ((5 : ℕ) : Cardinal) ≤ ((n + 1 : ℕ) : Cardinal) := by simpa using hbound
    exact_mod_cast this
  exact_mod_cast (show 4 ≤ n by omega)

/-- Proof of `C20c` (`cor_5_4_part3_sebbar_arbitrary_lattice`). -/
theorem cor_5_4_part3_sebbar_arbitrary_lattice_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (L : OrientedLattice τ)
    (hmain : (5 : Cardinal) ≤ trdegQbar (gensF2 τ)) :
    (4 : Cardinal) ≤ trdegQbar (latticeField L) := by
  have hΔ_ne : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 :=
    sec3_E4_cube_sub_E6_sq_ne_zero_proved τ
  have hj_ne : jInvariant τ ≠ 0 := (sec3_nonCM_j_ne_zero_and_1728_proved τ hreg).1
  have hg3_sq : L.g₃ ^ 2 = ((jInvariant τ - 1728) / (27 * jInvariant τ)) * L.g₂ ^ 3 := by
    have hg2 := L.g₂_homog
    have hg3 := L.g₃_homog
    have hω := L.ω₁_ne_zero
    have ht := theta_ne_zero
    unfold jInvariant at hj_ne ⊢
    rw [hg2, hg3]
    field_simp [hΔ_ne, hreg.E₄_ne_zero, hω, ht]
    ring
  set K1 := QbarAdjoin (insert L.g₂ (latticeField L))
  set K2 := QbarAdjoin (insert L.g₃ (insert L.g₂ (latticeField L)))
  have hg3_alg : IsAlgebraic K1 L.g₃ := by
    have hj_mem : jInvariant τ ∈ K1 :=
      mem_QbarAdjoin_of_mem (Set.mem_insert_of_mem _ (by simp [latticeField]))
    have hg2_mem : L.g₂ ∈ K1 := mem_QbarAdjoin_of_mem (Set.mem_insert _ _)
    have hpow_mem : L.g₃ ^ 2 ∈ K1 := by
      rw [hg3_sq]
      exact mul_mem
        (div_mem (sub_mem hj_mem (ofNat_mem_QbarAdjoin 1728))
          (mul_mem (ofNat_mem_QbarAdjoin 27) hj_mem))
        (pow_mem hg2_mem 3)
    exact isAlgebraic_of_pow_mem (by norm_num) hpow_mem
  have hK2_le_K1 : algClosureInC K2 ≤ algClosureInC K1 := by
    rw [algClosureInC_adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy1
    · exact hg3_alg
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem hy1)
  have hF2_le_K2 : QbarAdjoin (gensF2 τ) ≤ K2 :=
    (gensF2_le_weierstrass_field τ L).trans
      (IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp [latticeField] at hy ⊢; tauto))
  have h5 : (5 : Cardinal) ≤ trdegQbar (insert L.g₂ (latticeField L)) :=
    (hmain.trans (trdegQbar_le_of_adjoin_le hF2_le_K2)).trans
      (trdeg_le_of_algClosureInC_le hK2_le_K1)
  have hbound : (5 : Cardinal) ≤ trdegQbar (latticeField L) + 1 :=
    h5.trans (trdegQbar_insert_le_add_one L.g₂ (latticeField L))
  have hfin_set : (latticeField L).Finite := by
    unfold latticeField
    exact ((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert _
  have hfin : trdegQbar (latticeField L) < ℵ₀ :=
    lt_of_le_of_lt (trdegQbar_le_cardinalMk _) (Cardinal.lt_aleph0_iff_set_finite.mpr hfin_set)
  rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
  rw [hn] at hbound ⊢
  have hnat : 5 ≤ n + 1 := by
    have : ((5 : ℕ) : Cardinal) ≤ ((n + 1 : ℕ) : Cardinal) := by simpa using hbound
    exact_mod_cast this
  exact_mod_cast (show 4 ≤ n by omega)

/-! ### C21a, C21b, C21c: Corollary 5.5 (Zeros of `E₂` and rational quasi-period ratios) -/

/-- Helper for `C21a`: `trdeg_ℚ ℚ(π, ω₁) ≤ 1` when `π` is algebraic over `ℚ(ω₁)`. -/
private lemma trdeg_rat_adjoin_pair_le_one {x y : ℂ}
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({y} : Set ℂ)) x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({x, y} : Set ℂ)) ≤ 1 := by
  let E1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({y} : Set ℂ)
  let E2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({x, y} : Set ℂ)
  have hE1_le_E2 : E1 ≤ E2 :=
    IntermediateField.adjoin.mono ℚ _ _ (by intro z hz; simp at hz ⊢; right; exact hz)
  let A1 : IntermediateField ℚ ℂ := (algebraicClosure E1 ℂ).restrictScalars ℚ
  have hE2_le_A1 : E2 ≤ A1 := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | hz
    · exact (mem_algebraicClosure_iff (F := E1) (E := ℂ)).mpr halg
    · rw [Set.mem_singleton_iff.mp hz]
      exact (algebraicClosure E1 ℂ).algebraMap_mem ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let _ : Algebra E1 A1 := RingHom.toAlgebra (IntermediateField.inclusion (show E1 ≤ A1 from hE1_le_E2.trans hE2_le_A1))
  have : IsScalarTower ℚ E1 A1 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE1_alg_A1 : Algebra.IsAlgebraic E1 A1 := by
    constructor
    intro ⟨z, hz⟩
    have hz_alg : IsAlgebraic E1 z := (mem_algebraicClosure_iff (F := E1) (E := ℂ)).mp hz
    obtain ⟨p, hp0, hpeval⟩ := hz_alg
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    have hcomp : (A1.val.toRingHom).comp (algebraMap E1 A1) = algebraMap E1 ℂ := rfl
    have hval := Polynomial.hom_eval₂ p (algebraMap E1 A1) A1.val.toRingHom ⟨z, hz⟩
    change (A1.val.toRingHom) (Polynomial.eval₂ (algebraMap E1 A1) ⟨z, hz⟩ p) = 0
    rw [hval, hcomp]
    simpa [Polynomial.aeval_def] using hpeval
  have : Algebra.IsAlgebraic E1 A1 := hE1_alg_A1
  have hE2_le_trdeg_A1 : Algebra.trdeg ℚ E2 ≤ Algebra.trdeg ℚ A1 :=
    trdeg_le_of_injective (IntermediateField.inclusion hE2_le_A1)
      (IntermediateField.inclusion_injective hE2_le_A1)
  have hA1_eq_E1 : Algebra.trdeg ℚ E1 = Algebra.trdeg ℚ A1 := by
    have hadd := trdeg_add_eq ℚ E1 (A := A1)
    rw [trdeg_eq_zero (R := E1) (A := A1), add_zero] at hadd
    exact hadd
  -- Show `trdeg ℚ E1 ≤ 1` since `E1` is algebraic over `Algebra.adjoin ℚ {y}`
  let s1 : Set E1 := {⟨y, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)⟩}
  have halg1 : Algebra.IsAlgebraic (Algebra.adjoin ℚ s1) E1 := by
    constructor
    intro ⟨z, hz⟩
    have hz_alg : IsAlgebraic (Algebra.adjoin ℚ ({y} : Set ℂ)) z :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := ℚ) (s := ({y} : Set ℂ))).mp
        (by simpa using (isAlgebraic_algebraMap (R := E1) (A := ℂ) ⟨z, hz⟩))
    obtain ⟨p, hp0, hpeval⟩ := hz_alg
    have hmem_sub : ∀ w, w ∈ Algebra.adjoin ℚ ({y} : Set ℂ) →
        ∃ hw : w ∈ E1, (⟨w, hw⟩ : E1) ∈ Algebra.adjoin ℚ s1 := by
      intro w hw
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
      · intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact ⟨IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y),
          Algebra.subset_adjoin (Set.mem_singleton _)⟩
      · intro r
        exact ⟨E1.algebraMap_mem r, (Algebra.adjoin ℚ s1).algebraMap_mem r⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨add_mem hu1 hv1, add_mem hu2 hv2⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨mul_mem hu1 hv1, mul_mem hu2 hv2⟩
    let g : Algebra.adjoin ℚ ({y} : Set ℂ) →+* Algebra.adjoin ℚ s1 :=
      { toFun := fun a => ⟨⟨a.1, (hmem_sub a.1 a.2).1⟩, (hmem_sub a.1 a.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map g, ?_, ?_⟩
    · intro h0
      apply hp0
      ext k
      have hk := congr_arg (fun q : Polynomial (Algebra.adjoin ℚ s1) => ((q.coeff k).1).1) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      have hk' : ((p.coeff k) : ℂ) = 0 := by simpa [g] using hk
      simpa using hk'
    · apply Subtype.ext
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (IntermediateField.val E1).toRingHom.comp
          ((algebraMap (Algebra.adjoin ℚ s1) E1).comp g) =
          algebraMap (Algebra.adjoin ℚ ({y} : Set ℂ)) ℂ := rfl
      have hval := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin ℚ s1) E1).comp g)
        (IntermediateField.val E1).toRingHom ⟨z, hz⟩
      change (IntermediateField.val E1).toRingHom
        (Polynomial.eval₂ ((algebraMap (Algebra.adjoin ℚ s1) E1).comp g) ⟨z, hz⟩ p) = 0
      rw [hval, hcomp]
      simpa [Polynomial.aeval_def] using hpeval
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s1) E1 := halg1
  have hE1_le : Algebra.trdeg ℚ E1 ≤ 1 := by
    simpa [s1] using Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := ℚ) (A := E1) (s := s1)
  calc Algebra.trdeg ℚ E2 ≤ Algebra.trdeg ℚ A1 := hE2_le_trdeg_A1
    _ = Algebra.trdeg ℚ E1 := hA1_eq_E1.symm
    _ ≤ 1 := hE1_le

/-- Proof of `C21a` (`cor_5_5_part1_e2_zero_nonCM`). -/
theorem cor_5_5_part1_e2_zero_nonCM_proved (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (ρ : UpperHalfPlane) (hzero : EisensteinSeries.E2 ρ = 0) :
    IsNonCM ρ := by
  intro hcm
  rcases hcm with ⟨A, B, C, hA, hC, hquad⟩
  set g : ℕ := Int.gcd A (Int.gcd B.natAbs C.natAbs)
  have hg_pos : 0 < g := by
    exact Nat.pos_of_ne_zero (fun hg0 => (ne_of_gt hA) (Int.gcd_eq_zero_iff.mp hg0).1)
  have hg_dvd_A : (g : ℤ) ∣ A := Int.gcd_dvd_left A _
  have hg_dvd_BC : (g : ℤ) ∣ (Int.gcd B.natAbs C.natAbs : ℤ) := Int.gcd_dvd_right A _
  have hnatAbs_dvd_self : ∀ z : ℤ, (z.natAbs : ℤ) ∣ z := fun z => by
    rcases Int.natAbs_eq z with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have hg_dvd_B : (g : ℤ) ∣ B :=
    dvd_trans hg_dvd_BC (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) (hnatAbs_dvd_self B))
  have hg_dvd_C : (g : ℤ) ∣ C :=
    dvd_trans hg_dvd_BC (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (hnatAbs_dvd_self C))
  set A' : ℤ := A / (g : ℤ)
  set B' : ℤ := B / (g : ℤ)
  set C' : ℤ := C / (g : ℤ)
  have hA_eq : A = (g : ℤ) * A' := (Int.mul_ediv_cancel' hg_dvd_A).symm
  have hB_eq : B = (g : ℤ) * B' := (Int.mul_ediv_cancel' hg_dvd_B).symm
  have hC_eq : C = (g : ℤ) * C' := (Int.mul_ediv_cancel' hg_dvd_C).symm
  have hA' : 0 < A' := by
    have hgZ : (0 : ℤ) < (g : ℤ) := by omega
    nlinarith [hA_eq, hA]
  have hC' : 0 < C' := by
    have hgZ : (0 : ℤ) < (g : ℤ) := by omega
    nlinarith [hC_eq, hC]
  have hprim : Int.gcd A' (Int.gcd B'.natAbs C'.natAbs) = 1 := by
    set d := Int.gcd A' (Int.gcd B'.natAbs C'.natAbs)
    have hd_dvd_A' : (d : ℤ) ∣ A' := Int.gcd_dvd_left A' _
    have hd_dvd_BC' : (d : ℤ) ∣ (Int.gcd B'.natAbs C'.natAbs : ℤ) := Int.gcd_dvd_right A' _
    have hd_dvd_B' : (d : ℤ) ∣ B' :=
      dvd_trans hd_dvd_BC' (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) (hnatAbs_dvd_self B'))
    have hd_dvd_C' : (d : ℤ) ∣ C' :=
      dvd_trans hd_dvd_BC' (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (hnatAbs_dvd_self C'))
    have hgd_dvd_A : ((g * d : ℕ) : ℤ) ∣ A := by
      rw [Nat.cast_mul, hA_eq]; exact mul_dvd_mul_left _ hd_dvd_A'
    have hgd_dvd_B : ((g * d : ℕ) : ℤ) ∣ B := by
      rw [Nat.cast_mul, hB_eq]; exact mul_dvd_mul_left _ hd_dvd_B'
    have hgd_dvd_C : ((g * d : ℕ) : ℤ) ∣ C := by
      rw [Nat.cast_mul, hC_eq]; exact mul_dvd_mul_left _ hd_dvd_C'
    have hdvd_natAbs : ∀ (m : ℕ) (z : ℤ), (m : ℤ) ∣ z → m ∣ z.natAbs := fun m z ⟨k, hk⟩ =>
      ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hgd_dvd_g : g * d ∣ g := by
      have h1 : g * d ∣ Int.gcd B.natAbs C.natAbs :=
        Nat.dvd_gcd (hdvd_natAbs (g * d) B hgd_dvd_B) (hdvd_natAbs (g * d) C hgd_dvd_C)
      exact Nat.dvd_gcd (hdvd_natAbs (g * d) A hgd_dvd_A) h1
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd_dvd_g
    have hd_pos : 0 < d :=
      Nat.pos_of_ne_zero (fun hd0 => (ne_of_gt hA') (Int.gcd_eq_zero_iff.mp hd0).1)
    nlinarith
  have hquad' : (A' : ℂ) + (B' : ℂ) * (ρ : ℂ) + (C' : ℂ) * (ρ : ℂ) ^ 2 = 0 := by
    have hg_ne : ((g : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hmul : ((g : ℤ) : ℂ) * ((A' : ℂ) + (B' : ℂ) * (ρ : ℂ) + (C' : ℂ) * (ρ : ℂ) ^ 2) = 0 := by
      calc ((g : ℤ) : ℂ) * ((A' : ℂ) + (B' : ℂ) * (ρ : ℂ) + (C' : ℂ) * (ρ : ℂ) ^ 2)
          = (((g : ℤ) * A' : ℤ) : ℂ) + (((g : ℤ) * B' : ℤ) : ℂ) * (ρ : ℂ) +
              (((g : ℤ) * C' : ℤ) : ℂ) * (ρ : ℂ) ^ 2 := by push_cast; ring
        _ = (A : ℂ) + (B : ℂ) * (ρ : ℂ) + (C : ℂ) * (ρ : ℂ) ^ 2 := by
            rw [← hA_eq, ← hB_eq, ← hC_eq]
        _ = 0 := hquad
    exact (mul_eq_zero.mp hmul).resolve_left hg_ne
  have hcm' : IsCM ρ := ⟨A, B, C, hA, hC, hquad⟩
  obtain ⟨L, hQ⟩ := hmod.exists_model ρ hcm'
  obtain ⟨κ, hκ, hrel⟩ := hBW.cm_quasi_period_rel ρ A' B' C' hA' hC' hprim hquad' L hQ
  have htr2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({(Real.pi : ℂ), L.ω₁} : Set ℂ)) = 2 :=
    hChu.trdeg_pi_omega1 ρ hcm' L hQ
  have hη₁ : L.η₁ = 0 := by rw [L.η₁_homog, hzero, mul_zero, mul_zero]
  have hρ_ne : (ρ : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hpos : 0 < ρ.im := ρ.2
    simp at him
    linarith
  have hC'_ne : (C' : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hC')
  have hω₂ : L.ω₂ = (ρ : ℂ) * L.ω₁ := (div_eq_iff L.ω₁_ne_zero).mp L.ratio_eq
  have hη₂ : L.η₂ = -(κ / (C' : ℂ)) * L.ω₁ := by
    rw [hη₁, mul_zero, zero_sub, hω₂] at hrel
    have h1 : (ρ : ℂ) * ((C' : ℂ) * L.η₂ + κ * L.ω₁) = 0 := by linear_combination -hrel
    have h2 : (C' : ℂ) * L.η₂ + κ * L.ω₁ = 0 := (mul_eq_zero.mp h1).resolve_left hρ_ne
    field_simp [hC'_ne]
    linear_combination h2
  have hpi_eq : (Real.pi : ℂ) = (κ / (2 * (C' : ℂ) * Complex.I)) * L.ω₁ ^ 2 := by
    have hleg := L.legendre_rel
    rw [hη₁, zero_mul, zero_sub, hη₂] at hleg
    unfold theta at hleg
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hleg' : κ * L.ω₁ ^ 2 = 2 * (Real.pi : ℂ) * Complex.I * (C' : ℂ) := by
      field_simp [hC'_ne] at hleg
      linear_combination hleg
    field_simp [hC'_ne, hI]
    linear_combination -hleg'
  have hc_Qbar : κ / (2 * (C' : ℂ) * Complex.I) ∈ Qbar :=
    div_mem hκ (mul_mem (mul_mem (natCast_mem_Qbar 2) (intCast_mem_Qbar C')) I_mem_Qbar)
  set E1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({L.ω₁} : Set ℂ)
  have hpi_alg : IsAlgebraic E1 (Real.pi : ℂ) := by
    have hc_alg_Q : IsAlgebraic ℚ (κ / (2 * (C' : ℂ) * Complex.I)) :=
      (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hc_Qbar
    have hc_alg_E1 : IsAlgebraic E1 (κ / (2 * (C' : ℂ) * Complex.I)) :=
      hc_alg_Q.tower_top E1
    have hω1_sq_E1 : IsAlgebraic E1 (L.ω₁ ^ 2) :=
      isAlgebraic_algebraMap (R := E1)
        (⟨L.ω₁ ^ 2, E1.pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) 2⟩ : E1)
    rw [hpi_eq]
    exact hc_alg_E1.mul hω1_sq_E1
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({(Real.pi : ℂ), L.ω₁} : Set ℂ)) ≤ 1 :=
    trdeg_rat_adjoin_pair_le_one hpi_alg
  rw [htr2] at hle1
  have hnat : 2 ≤ 1 := by exact_mod_cast hle1
  omega

private lemma e2_zero_indepE_and_trans (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (ρ : UpperHalfPlane) (hzero : EisensteinSeries.E2 ρ = 0)
    (hmain : IsNonCM ρ → (5 : Cardinal) ≤ trdegQbar (gensF2 ρ)) :
    AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), ModularForm.E₄ ρ, ModularForm.E₆ ρ] ∧
      (ρ : ℂ) ∉ Qbar := by
  have hncm : IsNonCM ρ := cor_5_5_part1_e2_zero_nonCM_proved hmod hBW hChu ρ hzero
  have h5 : (5 : Cardinal) ≤ trdegQbar (gensF2 ρ) := hmain hncm
  have heqE : QbarAdjoin (gensF2 ρ) =
      QbarAdjoin (Set.range ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), ModularForm.E₄ ρ, ModularForm.E₆ ρ]) := by
    rw [range_vec5]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · rw [hzero]; exact zero_mem _
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
    · exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp [gensF2] at hy ⊢; tauto)
  have hindE : AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), ModularForm.E₄ ρ, ModularForm.E₆ ρ] :=
    algIndepQbar_of_trdeg_ge_card _ (by rwa [← trdegQbar_eq_of_adjoin_eq heqE])
  exact ⟨hindE, not_mem_Qbar_of_algIndepQbar hindE (0 : Fin 5)⟩

/-- Proof of `C21b` (`cor_5_5_part2_e2_zero_indep_and_sharpness`). -/
theorem cor_5_5_part2_e2_zero_indep_and_sharpness_proved (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (ρ : UpperHalfPlane) (hzero : EisensteinSeries.E2 ρ = 0)
    (hreg : IsNonCM ρ → NonCMRegularity ρ)
    (hmain : IsNonCM ρ → (5 : Cardinal) ≤ trdegQbar (gensF2 ρ)) :
    AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), ModularForm.E₄ ρ, ModularForm.E₆ ρ] ∧
      jDeriv2 ρ =
        (7 * jInvariant ρ - 6912) / (6 * jInvariant ρ * (jInvariant ρ - 1728)) * jDeriv ρ ^ 2 ∧
      AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), jInvariant ρ, jDeriv ρ] ∧
      (ρ : ℂ) ∉ Qbar ∧
      (∀ L : OrientedLattice ρ, L.ω₁ = 1 → trdegQbar (latticeField L) = 4) := by
  have hncm : IsNonCM ρ := cor_5_5_part1_e2_zero_nonCM_proved hmod hBW hChu ρ hzero
  obtain ⟨hindE, hρ_trans⟩ := e2_zero_indepE_and_trans hmod hBW hChu ρ hzero hmain
  have h5 : (5 : Cardinal) ≤ trdegQbar (gensF2 ρ) := hmain hncm
  have hregρ : NonCMRegularity ρ := hreg hncm
  have hderiv := lemma_3_1_part2_derivatives_proved ρ hregρ
  have hfeq := lemma_3_1_part2_field_eq_proved ρ hregρ
  have hd1 : jDeriv ρ = theta * jLogDeriv ρ := hderiv.1
  have hd2 : jDeriv2 ρ = theta ^ 2 * jLogDeriv2 ρ := hderiv.2.1
  have hD2 : jLogDeriv2 ρ =
      (1 / 6 : ℂ) * EisensteinSeries.E2 ρ * jLogDeriv ρ +
        (7 * jInvariant ρ - 6912) / (6 * jInvariant ρ * (jInvariant ρ - 1728)) *
          jLogDeriv ρ ^ 2 := hderiv.2.2.2.2
  have hj''_eq : jDeriv2 ρ =
      (7 * jInvariant ρ - 6912) / (6 * jInvariant ρ * (jInvariant ρ - 1728)) * jDeriv ρ ^ 2 := by
    rw [hd2, hD2, hzero, hd1]
    ring
  have hF2_eq_J5 : QbarAdjoin (gensF2 ρ) =
      QbarAdjoin (Set.range ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), jInvariant ρ, jDeriv ρ]) := by
    rw [range_vec5]
    set S5 : Set ℂ := {(ρ : ℂ), nome ρ, (Real.pi : ℂ), jInvariant ρ, jDeriv ρ}
    have hj''_mem : jDeriv2 ρ ∈ QbarAdjoin S5 := by
      rw [hj''_eq]
      have hj : jInvariant ρ ∈ QbarAdjoin S5 := mem_QbarAdjoin_of_mem (by simp [S5])
      have hj' : jDeriv ρ ∈ QbarAdjoin S5 := mem_QbarAdjoin_of_mem (by simp [S5])
      exact mul_mem
        (div_mem
          (sub_mem (mul_mem (ofNat_mem_QbarAdjoin 7) hj) (ofNat_mem_QbarAdjoin 6912))
          (mul_mem (mul_mem (ofNat_mem_QbarAdjoin 6) hj) (sub_mem hj (ofNat_mem_QbarAdjoin 1728))))
        (pow_mem hj' 2)
    have hsubJ : QbarAdjoin {(Real.pi : ℂ), jInvariant ρ, jDeriv ρ, jDeriv2 ρ} ≤ QbarAdjoin S5 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact hj''_mem
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact mem_QbarAdjoin_of_mem (by simp [S5])
      · exact hsubJ (by rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp))
      · exact hsubJ (by rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp))
      · exact hsubJ (by rw [← hfeq]; exact mem_QbarAdjoin_of_mem (by simp))
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF2])
      · have hm : jInvariant ρ ∈ QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 ρ, ModularForm.E₄ ρ, ModularForm.E₆ ρ} := by
          rw [hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp [gensF2] at hy ⊢; tauto) hm
      · have hm : jDeriv ρ ∈ QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 ρ, ModularForm.E₄ ρ, ModularForm.E₆ ρ} := by
          rw [hfeq]; exact mem_QbarAdjoin_of_mem (by simp)
        exact IntermediateField.adjoin.mono Qbar _ _ (by intro y hy; simp [gensF2] at hy ⊢; tauto) hm
  have hindJ : AlgIndepQbar ![(ρ : ℂ), nome ρ, (Real.pi : ℂ), jInvariant ρ, jDeriv ρ] :=
    algIndepQbar_of_trdeg_ge_card _ (by rwa [← trdegQbar_eq_of_adjoin_eq hF2_eq_J5])
  have hsharp : ∀ L : OrientedLattice ρ, L.ω₁ = 1 → trdegQbar (latticeField L) = 4 := by
    intro L hω₁
    have hge : (4 : Cardinal) ≤ trdegQbar (latticeField L) :=
      cor_5_4_part3_sebbar_arbitrary_lattice_proved ρ hncm hregρ L h5
    have hω₂ : L.ω₂ = (ρ : ℂ) := by
      have h := L.ratio_eq
      rw [hω₁, div_one] at h
      exact h
    have hη₁ : L.η₁ = 0 := by rw [L.η₁_homog, hzero, mul_zero, mul_zero]
    have hη₂ : L.η₂ = -theta := by
      have h := L.legendre_rel
      rw [hη₁, zero_mul, zero_sub, hω₁, mul_one] at h
      linear_combination -h
    have hle : QbarAdjoin (latticeField L) ≤ QbarAdjoin {(ρ : ℂ), nome ρ, jInvariant ρ, (Real.pi : ℂ)} := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · exact mem_QbarAdjoin_of_mem (by simp)
      · rw [hω₁]; exact one_mem _
      · rw [hω₂]; exact mem_QbarAdjoin_of_mem (by simp)
      · rw [hη₁]; exact zero_mem _
      · rw [hη₂]
        exact neg_mem (theta_mem_QbarAdjoin_of_pi (mem_QbarAdjoin_of_mem (by simp)))
    have hle4 : trdegQbar (latticeField L) ≤ 4 :=
      (trdegQbar_le_of_adjoin_le hle).trans
        ((trdegQbar_le_cardinalMk _).trans (card_four_le _ _ _ _))
    exact le_antisymm hle4 hge
  exact ⟨hindE, hj''_eq, hindJ, hρ_trans, hsharp⟩

/-- Proof of `C21c` (`cor_5_5_part3_rational_quasi_period_ratio`). -/
theorem cor_5_5_part3_rational_quasi_period_ratio_proved (hmod : ExistsQbarModelOfCM)
    (hBW : BW25CMQuasiPeriodHyp) (hChu : ChudnovskyPeriodHyp)
    (τ : UpperHalfPlane) (L : OrientedLattice τ) (c₀ d₀ : ℤ)
    (hcd : c₀ ≠ 0 ∨ d₀ ≠ 0)
    (hrel : (d₀ : ℂ) * L.η₁ + (c₀ : ℂ) * L.η₂ = 0)
    (_hreg : ∀ ρ : UpperHalfPlane, IsNonCM ρ → NonCMRegularity ρ)
    (hmain : ∀ ρ : UpperHalfPlane, IsNonCM ρ → (5 : Cardinal) ≤ trdegQbar (gensF2 ρ)) :
    (τ : ℂ) ∉ Qbar := by
  set g : ℕ := Int.gcd c₀ d₀
  have hg_pos : 0 < g := by
    exact Nat.pos_of_ne_zero (fun hg0 => by
      have h0 := Int.gcd_eq_zero_iff.mp hg0
      rcases hcd with hc | hd
      · exact hc h0.1
      · exact hd h0.2)
  have hg_dvd_c : (g : ℤ) ∣ c₀ := Int.gcd_dvd_left c₀ d₀
  have hg_dvd_d : (g : ℤ) ∣ d₀ := Int.gcd_dvd_right c₀ d₀
  set c : ℤ := c₀ / (g : ℤ)
  set d : ℤ := d₀ / (g : ℤ)
  have hc_eq : c₀ = (g : ℤ) * c := (Int.mul_ediv_cancel' hg_dvd_c).symm
  have hd_eq : d₀ = (g : ℤ) * d := (Int.mul_ediv_cancel' hg_dvd_d).symm
  have hrel' : (d : ℂ) * L.η₁ + (c : ℂ) * L.η₂ = 0 := by
    have hg_ne : ((g : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hmul : ((g : ℤ) : ℂ) * ((d : ℂ) * L.η₁ + (c : ℂ) * L.η₂) = 0 := by
      calc ((g : ℤ) : ℂ) * ((d : ℂ) * L.η₁ + (c : ℂ) * L.η₂)
          = (((g : ℤ) * d : ℤ) : ℂ) * L.η₁ + (((g : ℤ) * c : ℤ) : ℂ) * L.η₂ := by push_cast; ring
        _ = (d₀ : ℂ) * L.η₁ + (c₀ : ℂ) * L.η₂ := by rw [← hc_eq, ← hd_eq]
        _ = 0 := hrel
    exact (mul_eq_zero.mp hmul).resolve_left hg_ne
  have hcop : Int.gcd c d = 1 := by
    set e := Int.gcd c d
    have he_dvd_c : (e : ℤ) ∣ c := Int.gcd_dvd_left c d
    have he_dvd_d : (e : ℤ) ∣ d := Int.gcd_dvd_right c d
    have hge_dvd_c0 : ((g * e : ℕ) : ℤ) ∣ c₀ := by
      rw [Nat.cast_mul, hc_eq]; exact mul_dvd_mul_left _ he_dvd_c
    have hge_dvd_d0 : ((g * e : ℕ) : ℤ) ∣ d₀ := by
      rw [Nat.cast_mul, hd_eq]; exact mul_dvd_mul_left _ he_dvd_d
    have hdvd_natAbs : ∀ (m : ℕ) (z : ℤ), (m : ℤ) ∣ z → m ∣ z.natAbs := fun m z ⟨k, hk⟩ =>
      ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hge_dvd_g : g * e ∣ g :=
      Nat.dvd_gcd (hdvd_natAbs (g * e) c₀ hge_dvd_c0) (hdvd_natAbs (g * e) d₀ hge_dvd_d0)
    have hle : g * e ≤ g := Nat.le_of_dvd hg_pos hge_dvd_g
    have he_pos : 0 < e := Nat.pos_of_ne_zero (fun he0 => by
      have h0 := Int.gcd_eq_zero_iff.mp he0
      rcases hcd with hc | hd
      · exact hc (by rw [hc_eq, h0.1, mul_zero])
      · exact hd (by rw [hd_eq, h0.2, mul_zero]))
    nlinarith
  set a : ℤ := Int.gcdB c d
  set b : ℤ := -Int.gcdA c d
  have hbez : a * d - b * c = 1 := by
    have h := Int.gcd_eq_gcd_ab c d
    rw [hcop] at h
    push_cast at h
    dsimp only [a, b]
    linarith
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact hbez⟩
  set ρ : UpperHalfPlane := γ • τ
  have hdenom_val : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL (γ.map (Int.castRingHom ℝ))) (τ : ℂ) =
      (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
    change ((c : ℝ) : ℂ) * (τ : ℂ) + ((d : ℝ) : ℂ) = (c : ℂ) * (τ : ℂ) + (d : ℂ)
    simp
  have hE2_zero : EisensteinSeries.E2 ρ = 0 := by
    have hact := congrFun (EisensteinSeries.E2_slash_action γ) τ
    simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      EisensteinSeries.D2, riemannZeta_two] at hact
    have hden_eq : ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ≠ 0 := by
      rw [← hdenom_val]
      exact UpperHalfPlane.denom_ne_zero _ τ
    have hγ10 : (γ 1 0 : ℤ) = c := rfl
    have hslash : EisensteinSeries.E2 ρ * ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ (-(2 : ℤ)) =
        EisensteinSeries.E2 τ -
          (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) *
            (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / ((c : ℂ) * (τ : ℂ) + (d : ℂ))) := by
      simpa [ρ, hγ10, hdenom_val] using hact
    have hω₂ : L.ω₂ = (τ : ℂ) * L.ω₁ := (div_eq_iff L.ω₁_ne_zero).mp L.ratio_eq
    have hleg : L.η₁ * ((τ : ℂ) * L.ω₁) - L.η₂ * L.ω₁ = theta := by
      simpa [hω₂] using L.legendre_rel
    have hω₁ : L.ω₁ ≠ 0 := L.ω₁_ne_zero
    have hη₂_expr : L.η₂ = (τ : ℂ) * L.η₁ - theta / L.ω₁ := by
      field_simp [hω₁]
      linear_combination -hleg
    have hlin : ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * L.η₁ = (c : ℂ) * theta / L.ω₁ := by
      rw [hη₂_expr] at hrel'
      linear_combination hrel'
    have hE2_τ : EisensteinSeries.E2 τ = 3 * L.ω₁ * L.η₁ / (Real.pi : ℂ) ^ 2 :=
      (lemma_3_1_part1_proved L).1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrhs0 : EisensteinSeries.E2 τ -
        (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) *
          (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / ((c : ℂ) * (τ : ℂ) + (d : ℂ))) = 0 := by
      rw [hE2_τ]
      have hstep : ((c : ℂ) * (τ : ℂ) + (d : ℂ)) * (L.ω₁ * L.η₁) = (c : ℂ) * theta := by
        have := congrArg (L.ω₁ * ·) hlin
        field_simp [hω₁] at this
        linear_combination this
      unfold theta at hstep
      field_simp [hpi, hden_eq]
      linear_combination 3 * hstep
    rw [hrhs0] at hslash
    have hpow_ne : ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ (-(2 : ℤ)) ≠ 0 := zpow_ne_zero _ hden_eq
    exact (mul_eq_zero.mp hslash).resolve_right hpow_ne
  have hρ_trans : (ρ : ℂ) ∉ Qbar :=
    (e2_zero_indepE_and_trans hmod hBW hChu ρ hE2_zero (hmain ρ)).2
  intro hτ_Qbar
  apply hρ_trans
  have hρ_val : (ρ : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    have h := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (UpperHalfPlane.specialLinearGroup_apply γ τ)
    change ((γ • τ : UpperHalfPlane) : ℂ) = _
    simpa [γ] using h
  rw [hρ_val]
  exact div_mem
    (add_mem (mul_mem (intCast_mem_Qbar a) hτ_Qbar) (intCast_mem_Qbar b))
    (add_mem (mul_mem (intCast_mem_Qbar c) hτ_Qbar) (intCast_mem_Qbar d))

end ModularSchanuel.Proofs
