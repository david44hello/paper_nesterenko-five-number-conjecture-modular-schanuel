/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.Basic
public import ModularSchanuel.Defs.GroupH
public import ModularSchanuel.Defs.Modular

@[expose] public section

/-!
# Section 4.1–4.2 Proofs: `H = GL₂ ⋉_det Gₐ`, `A_d`, Lemma 4.1, and Prop. 4.2 Core

Unconditional pure-Mathlib proofs of `C08a`, `C08b`, `C09a`, `C09b`, `C09c`, `C09d`,
`C10a`, `C10b`, `C12a`, `C12b`, and `C12c`.
-/

namespace ModularSchanuel

namespace Proofs

open Matrix
open scoped commutatorElement

/-! ### C08a & C08b: Torus action and discrepancy formula -/

/-- Proof of `C08a` (`sec4_1_torus_action_hom`). -/
theorem sec4_1_torus_action_hom_proved {F : Type*} [Field F] (g g' : GroupH F) :
    torusMatrix (g * g') = torusMatrix g * torusMatrix g' ∧
      torusMatrix (1 : GroupH F) = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [torusMatrix, map_mul]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [torusMatrix]

/-- Proof of `C08b` (`sec4_1_discrepancy_formula`). -/
theorem sec4_1_discrepancy_formula_proved (cE T : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (logq z : ℂ) (hdet : cE.det.val = theta) :
    (⟨cE, logq⟩ : GroupH ℂ)⁻¹ * ⟨T, z⟩ = ⟨cE⁻¹ * T, (z - logq) / theta⟩ := by
  apply GroupH.ext
  · simp
  · simp only [GroupH.mul_b, GroupH.inv_a, GroupH.inv_b, map_inv, Units.val_inv_eq_inv_val, hdet]
    ring

/-! ### C09a: Exact dimension `N_d = dim_F A_d = choose(d + 5, 5)` -/

private abbrev BoundedTuple (n d : ℕ) : Type :=
  {v : Fin n → ℕ // ∑ i, v i ≤ d}

private def boundedTupleFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).filter (fun v => ∑ i, v i ≤ d)

private lemma mem_boundedTupleFinset {n d : ℕ} {v : Fin n → ℕ} :
    v ∈ boundedTupleFinset n d ↔ ∑ i, v i ≤ d := by
  simp only [boundedTupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : v i ≤ ∑ j, v j :=
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private noncomputable instance instFintypeBoundedTuple (n d : ℕ) : Fintype (BoundedTuple n d) :=
  Fintype.ofFinset (boundedTupleFinset n d) (fun _ => mem_boundedTupleFinset)

private lemma card_boundedTuple : ∀ n d : ℕ, Fintype.card (BoundedTuple n d) = Nat.choose (d + n) n
  | 0, d => by
    let _ : Unique (BoundedTuple 0 d) :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun x => Subtype.ext (funext fun i => Fin.elim0 i) }
    simp
  | n + 1, 0 => by
    let _ : Unique (BoundedTuple (n + 1) 0) :=
      { default := ⟨fun _ => 0, by simp⟩
        uniq := fun x => by
          apply Subtype.ext
          funext i
          have hi : x.1 i ≤ ∑ j, x.1 j :=
            Finset.single_le_sum (f := x.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hx : ∑ j, x.1 j ≤ 0 := x.2
          have h0 : x.1 i = 0 := by omega
          exact h0 }
    simp
  | n + 1, d + 1 => by
    let e : BoundedTuple (n + 1) (d + 1) ≃ BoundedTuple n (d + 1) ⊕ BoundedTuple (n + 1) d :=
      { toFun := fun v =>
          if h0 : v.1 0 = 0 then
            Sum.inl ⟨Fin.tail v.1, by
              have hsum := v.2
              rw [Fin.sum_univ_succ, h0, zero_add] at hsum
              exact hsum⟩
          else
            Sum.inr ⟨Function.update v.1 0 (v.1 0 - 1), by
              have hsum := v.2
              rw [Fin.sum_univ_succ] at hsum ⊢
              simp only [Function.update_self]
              have htail : ∀ i : Fin n, Function.update v.1 0 (v.1 0 - 1) i.succ = v.1 i.succ :=
                fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
              simp only [htail]
              omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl u => ⟨Fin.cons 0 u.1, by
              rw [Fin.sum_univ_succ]
              simpa using u.2⟩
          | Sum.inr w => ⟨Function.update w.1 0 (w.1 0 + 1), by
              have hsum := w.2
              rw [Fin.sum_univ_succ] at hsum ⊢
              simp only [Function.update_self]
              have htail : ∀ i : Fin n, Function.update w.1 0 (w.1 0 + 1) i.succ = w.1 i.succ :=
                fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
              simp only [htail]
              omega⟩
        left_inv := fun v => by
          by_cases h0 : v.1 0 = 0
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ ?_ i
            · simpa using h0.symm
            · intro j; simp [Fin.tail]
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ ?_ i
            · simp only [Function.update_self]
              omega
            · intro j
              simp
        right_inv := fun s => by
          cases s with
          | inl u =>
            simp only [Fin.cons_zero, ↓reduceDIte]
            congr 1
          | inr w =>
            have hne : Function.update w.1 0 (w.1 0 + 1) 0 ≠ 0 := by simp
            simp only [hne, ↓reduceDIte]
            congr 1
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j
              simp }
    rw [Fintype.card_congr e, Fintype.card_sum, card_boundedTuple n (d + 1),
      card_boundedTuple (n + 1) d]
    have h1 : d + 1 + n = d + n + 1 := by omega
    have h2 : d + (n + 1) = d + n + 1 := by omega
    have h3 : d + 1 + (n + 1) = d + n + 2 := by omega
    rw [h1, h2, h3]
    exact (Nat.choose_succ_succ (d + n + 1) n).symm

private noncomputable def boundedFinsuppEquiv (n d : ℕ) :
    {m : Fin n →₀ ℕ // m.sum (fun _ k => k) ≤ d} ≃ BoundedTuple n d where
  toFun m := ⟨fun i => m.1 i, by
    have h := m.2
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm v.1, by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using v.2⟩
  left_inv m := by
    ext i
    simp
  right_inv v := by
    ext i
    simp

private noncomputable def polySpaceEquiv (F : Type*) [Field F] (n d : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin n) F d ≃ₗ[F] (BoundedTuple n d → F) := by
  refine
    { toFun := fun P v => P.1.coeff ((boundedFinsuppEquiv n d).symm v).1
      map_add' := fun P Q => by ext v; simp
      map_smul' := fun c P => by ext v; simp
      invFun := fun f =>
        ⟨∑ v : BoundedTuple n d, MvPolynomial.monomial ((boundedFinsuppEquiv n d).symm v).1 (f v), by
          rw [MvPolynomial.mem_restrictTotalDegree]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          refine Finset.sup_le fun v _ => ?_
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          exact ((boundedFinsuppEquiv n d).symm v).2⟩
      left_inv := fun P => by
        apply Subtype.ext
        ext m
        dsimp only
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m.sum (fun _ k => k) ≤ d
        · let v0 : BoundedTuple n d := boundedFinsuppEquiv n d ⟨m, hm⟩
          rw [Finset.sum_eq_single v0]
          · simp [v0, MvPolynomial.coeff_monomial]
          · intro v _ hv
            have hne : ((boundedFinsuppEquiv n d).symm v).1 ≠ m := by
              intro heq
              apply hv
              have hsub : (boundedFinsuppEquiv n d).symm v = ⟨m, hm⟩ := Subtype.ext heq
              have := congrArg (boundedFinsuppEquiv n d) hsub
              simpa [v0] using this
            simp [MvPolynomial.coeff_monomial, hne]
          · intro hmem; exact (hmem (Finset.mem_univ v0)).elim
        · have hP : P.1.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2
          have hcoeff0 : P.1.coeff m = 0 := by
            by_contra hc
            have hmem : m ∈ P.1.support := MvPolynomial.mem_support_iff.mpr hc
            have hle : m.sum (fun _ e => e) ≤ P.1.totalDegree :=
              Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
            exact hm (hle.trans hP)
          rw [hcoeff0]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : ((boundedFinsuppEquiv n d).symm v).1 ≠ m := by
            intro heq
            exact hm (heq ▸ ((boundedFinsuppEquiv n d).symm v).2)
          simp [MvPolynomial.coeff_monomial, hne]
      right_inv := fun f => by
        ext v
        dsimp only
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v]
        · simp [MvPolynomial.coeff_monomial]
        · intro w _ hw
          have hne : ((boundedFinsuppEquiv n d).symm w).1 ≠ ((boundedFinsuppEquiv n d).symm v).1 := by
            intro heq
            apply hw
            exact (boundedFinsuppEquiv n d).symm.injective (Subtype.ext heq)
          simp [MvPolynomial.coeff_monomial, hne]
        · intro hmem; exact (hmem (Finset.mem_univ v)).elim }

/-- Proof of `C09a` (`sec4_1_Ad_finrank`). -/
theorem sec4_1_Ad_finrank_proved (F : Type*) [Field F] (d : ℕ) :
    Module.finrank F (PolySpaceAd F d) = Nat.choose (d + 5) 5 := by
  rw [(polySpaceEquiv F 5 d).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact card_boundedTuple 5 d

/-! ### C09b, C09c, C09d: Zero defining ideal `I_d = 0`, translation, dual orbit span -/

private lemma mvpoly_eq_zero_of_eval_eq_zero :
    ∀ {n : ℕ} {F : Type*} [Field F] [Infinite F] (P : MvPolynomial (Fin n) F),
      (∀ v : Fin n → F, MvPolynomial.eval v P = 0) → P = 0
  | 0, F, _, _, P, h => by
    have h0 : MvPolynomial.eval Fin.elim0 P = 0 := h Fin.elim0
    have hcoeff : ∀ m : Fin 0 →₀ ℕ, P.coeff m = 0 := by
      intro m
      have hm : m = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hm
      have hev : MvPolynomial.eval Fin.elim0 P = P.coeff 0 := by
        rw [MvPolynomial.eval_eq']
        have hsupp : P.support ⊆ {0} := fun s _ =>
          Finset.mem_singleton.mpr (Finsupp.ext fun i => Fin.elim0 i)
        rw [Finset.sum_subset hsupp (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])]
        simp
      exact hev.symm.trans h0
    ext m
    simpa using hcoeff m
  | n + 1, F, _, _, P, h => by
    classical
    let Q : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n P
    suffices hQ : Q = 0 by
      have := congrArg (MvPolynomial.finSuccEquiv F n).symm hQ
      simpa [Q] using this
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_zero]
    apply mvpoly_eq_zero_of_eval_eq_zero (Q.coeff k)
    intro tail
    let q : Polynomial F := Q.map (MvPolynomial.eval tail)
    have hq_zero : q = 0 := by
      by_contra hne
      have hsub : (Set.univ : Set F) ⊆ (q.roots.toFinset : Set F) := by
        intro x _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have hev : Polynomial.eval x q = MvPolynomial.eval (Fin.cons x tail) P := by
          simpa [q, Q] using (MvPolynomial.eval_eq_eval_mv_eval' tail x P).symm
        rw [hev]
        exact h (Fin.cons x tail)
      exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
    have hck := congrArg (fun p : Polynomial F => p.coeff k) hq_zero
    simpa [q] using hck

/-- Proof of `C09b` (`sec4_1_zero_defining_ideal`). -/
theorem sec4_1_zero_defining_ideal_proved {F : Type*} [Field F] [Infinite F]
    (P : MvPolynomial (Fin 5) F) (hvan : ∀ g : GroupH F, evalAtH g P = 0) :
    P = 0 := by
  let detPoly : MvPolynomial (Fin 5) F :=
    MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
  have hdet_ne : detPoly ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0, 0, 1, 0]) h0
    simp [detPoly] at hev
  have hprod : detPoly * P = 0 := by
    apply mvpoly_eq_zero_of_eval_eq_zero
    intro v
    rw [map_mul]
    by_cases hd : v 0 * v 3 - v 1 * v 2 = 0
    · simp [detPoly, hd]
    · let A : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![v 0, v 1], ![v 2, v 3]]
      have hA : A.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simpa [A] using hd
      let g : GroupH F := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hA, v 4⟩
      have hv_eq : v = ![g.a.val 0 0, g.a.val 0 1, g.a.val 1 0, g.a.val 1 1, g.b] := by
        ext i
        fin_cases i <;> rfl
      have hP : MvPolynomial.eval v P = 0 := by
        rw [hv_eq]
        exact hvan g
      rw [hP, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hdet_ne

/-- Proof of `C09c` (`sec4_1_leftTranslate_evalAtOne`). -/
theorem sec4_1_leftTranslate_evalAtOne_proved {F : Type*} [Field F]
    (g : GroupH F) (P : GroupH F → F) :
    evalAtOne (leftTranslate g P) = P g⁻¹ := by
  simp [evalAtOne, leftTranslate]

/-- Proof of `C09d` (`sec4_3_orbit_dual_span_top`). -/
theorem sec4_3_orbit_dual_span_top_proved {F : Type*} [Field F] (d : ℕ)
    (Γ : Subgroup (GroupH F))
    (hdense : ∀ P : MvPolynomial (Fin 5) F, (∀ g ∈ Γ, evalAtH g P = 0) → P = 0) :
    Submodule.span F ((fun g : GroupH F => evalLinear F d g⁻¹) '' (Γ : Set (GroupH F))) = ⊤ := by
  set S : Submodule F (Module.Dual F (PolySpaceAd F d)) :=
    Submodule.span F ((fun g : GroupH F => evalLinear F d g⁻¹) '' (Γ : Set (GroupH F)))
  by_contra hne
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    apply hne
    have hsup := hcompl.sup_eq_top
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  obtain ⟨φ₀, hφ₀T, hφ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  let bT := Module.Basis.ofVectorSpace F T
  have hφ₀_sub : (⟨φ₀, hφ₀T⟩ : T) ≠ 0 := fun h => hφ₀_ne (congrArg Subtype.val h)
  have hex : ∃ i, bT.repr ⟨φ₀, hφ₀T⟩ i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ₀_sub
    exact bT.repr.injective (by ext i; simpa using hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let ψ : Module.Dual F T := bT.coord i₀
  have hψ : ψ ⟨φ₀, hφ₀T⟩ ≠ 0 := by
    simpa [ψ, Module.Basis.coord_apply] using hi₀
  let Φ : Module.Dual F (Module.Dual F (PolySpaceAd F d)) :=
    ψ.comp (Submodule.projectionOnto T S hcompl.symm)
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f => f φ₀) h0
    have hproj : Submodule.projectionOnto T S hcompl.symm φ₀ = ⟨φ₀, hφ₀T⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨φ₀, hφ₀T⟩
    simp only [Φ, LinearMap.comp_apply, hproj, LinearMap.zero_apply] at hval
    exact hψ hval
  have hΦ_ker : ∀ φ ∈ S, Φ φ = 0 := by
    intro φ hφ
    have hproj : Submodule.projectionOnto T S hcompl.symm φ = 0 :=
      Submodule.projectionOnto_apply_right hcompl.symm ⟨φ, hφ⟩
    simp [Φ, hproj]
  let P : PolySpaceAd F d := (Module.evalEquiv F (PolySpaceAd F d)).symm Φ
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hΦ_ne
    have := congrArg (Module.evalEquiv F (PolySpaceAd F d)) h0
    simpa [P] using this
  have hvan : ∀ g ∈ Γ, evalAtH g P.1 = 0 := by
    intro g hg
    have hg' : g⁻¹ ∈ Γ := Γ.inv_mem hg
    have hmem : evalLinear F d g ∈ S := by
      apply Submodule.subset_span
      exact ⟨g⁻¹, hg', by simp⟩
    have hker : Φ (evalLinear F d g) = 0 := hΦ_ker _ hmem
    have hev : evalLinear F d g P = Φ (evalLinear F d g) := by
      have := (Module.evalEquiv F (PolySpaceAd F d)).apply_symm_apply Φ
      exact congrArg (fun f => f (evalLinear F d g)) this
    have h0 : evalLinear F d g P = 0 := hev.trans hker
    exact h0
  exact hP_ne (Subtype.ext (hdense P.1 hvan))

/-! ### C10a & C10b: Lemma 4.1 (`SL₂` perfectness and surjection criterion) -/

private def sl2E12 {F : Type*} [Field F] (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

private def sl2E21 {F : Type*} [Field F] (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by rw [Matrix.det_fin_two]; simp⟩

private def sl2Diag {F : Type*} [Field F] (u : F) (hu : u ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of ![![u, 0], ![0, u⁻¹]], by rw [Matrix.det_fin_two]; simp [hu]⟩

private lemma sl2E12_mem_commutator {F : Type*} [Field F] [CharZero F] (t : F) :
    sl2E12 t ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have hmul : sl2Diag (2 : F) h2 * sl2E12 (t / 3) =
      sl2E12 t * sl2E12 (t / 3) * sl2Diag (2 : F) h2 := by
    apply Subtype.ext
    change (sl2Diag (2 : F) h2).1 * (sl2E12 (t / 3)).1 =
      ((sl2E12 t).1 * (sl2E12 (t / 3)).1) * (sl2Diag (2 : F) h2).1
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2Diag, sl2E12]
    fin_cases i <;> fin_cases j <;> simp
    field_simp [h2, h3]
    ring
  have heq : ⁅sl2Diag (2 : F) h2, sl2E12 (t / 3)⁆ = sl2E12 t := by
    rw [commutatorElement_def, hmul, mul_inv_cancel_right, mul_inv_cancel_right]
  rw [← heq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma sl2E21_mem_commutator {F : Type*} [Field F] [CharZero F] (t : F) :
    sl2E21 t ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have h2 : ((2 : F)⁻¹) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have hmul : sl2Diag ((2 : F)⁻¹) h2 * sl2E21 (t / 3) =
      sl2E21 t * sl2E21 (t / 3) * sl2Diag ((2 : F)⁻¹) h2 := by
    apply Subtype.ext
    change (sl2Diag ((2 : F)⁻¹) h2).1 * (sl2E21 (t / 3)).1 =
      ((sl2E21 t).1 * (sl2E21 (t / 3)).1) * (sl2Diag ((2 : F)⁻¹) h2).1
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2Diag, sl2E21]
    fin_cases i <;> fin_cases j <;> simp
    field_simp [h2, h3]
    ring
  have heq : ⁅sl2Diag ((2 : F)⁻¹) h2, sl2E21 (t / 3)⁆ = sl2E21 t := by
    rw [commutatorElement_def, hmul, mul_inv_cancel_right, mul_inv_cancel_right]
  rw [← heq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma sl2_mem_commutator_of_c_ne_zero {F : Type*} [Field F] [CharZero F]
    (M : Matrix.SpecialLinearGroup (Fin 2) F) (hc : M.1 1 0 ≠ 0) :
    M ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
  set a := M.1 0 0
  set b := M.1 0 1
  set c := M.1 1 0
  set d := M.1 1 1
  have hdet : a * d - b * c = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hfac : sl2E12 ((a - 1) / c) * sl2E21 c * sl2E12 ((d - 1) / c) = M := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2E12, sl2E21]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change (1 * 1 + (a - 1) / c * c) * 1 + (1 * 0 + (a - 1) / c * 1) * 0 = a
      field_simp [hc]; ring
    · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change (1 * 1 + (a - 1) / c * c) * ((d - 1) / c) + (1 * 0 + (a - 1) / c * 1) * 1 = b
      field_simp [hc]
      linear_combination hdet
    · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change (0 * 1 + 1 * c) * 1 + (0 * 0 + 1 * 1) * 0 = c
      ring
    · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change (0 * 1 + 1 * c) * ((d - 1) / c) + (0 * 0 + 1 * 1) * 1 = d
      field_simp [hc]; ring
  rw [← hfac]
  exact mul_mem (mul_mem (sl2E12_mem_commutator _) (sl2E21_mem_commutator _))
    (sl2E12_mem_commutator _)

/-- Proof of `C10a` (`lemma_4_1_sl2_perfect`). -/
theorem lemma_4_1_sl2_perfect_proved (F : Type*) [Field F] [CharZero F] :
    commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  by_cases hc : M.1 1 0 ≠ 0
  · exact sl2_mem_commutator_of_c_ne_zero M hc
  · push Not at hc
    have ha : M.1 0 0 ≠ 0 := by
      have hdet := M.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact left_ne_zero_of_mul_eq_one hdet
    have hM' : (sl2E21 (1 : F) * M).1 1 0 ≠ 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [sl2E21, hc, ha]
    have hprod : sl2E21 (1 : F) * M ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) :=
      sl2_mem_commutator_of_c_ne_zero (sl2E21 (1 : F) * M) hM'
    have hinv : (sl2E21 (1 : F))⁻¹ ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) :=
      inv_mem (sl2E21_mem_commutator 1)
    have hM : (sl2E21 (1 : F))⁻¹ * (sl2E21 (1 : F) * M) = M := inv_mul_cancel_left _ _
    rw [← hM]
    exact mul_mem hinv hprod

private lemma gmGa_commutator_u_eq_one {F : Type*} [Field F] (x y : GroupGmGa F) :
    ⁅x, y⁆.u = 1 := by
  simp only [commutatorElement_def, GroupGmGa.mul_u, GroupGmGa.inv_u]
  rw [mul_assoc, mul_assoc, mul_comm x.u⁻¹ y.u⁻¹, ← mul_assoc y.u, mul_inv_cancel, one_mul,
    mul_inv_cancel]

private lemma gmGa_comm_of_u_eq_one {F : Type*} [Field F] {x y : GroupGmGa F}
    (hx : x.u = 1) (hy : y.u = 1) :
    ⁅x, y⁆ = 1 := by
  apply GroupGmGa.ext
  · exact gmGa_commutator_u_eq_one x y
  · simp only [commutatorElement_def, GroupGmGa.mul_u, GroupGmGa.mul_b, GroupGmGa.inv_u,
      GroupGmGa.inv_b, GroupGmGa.one_b, hx, hy, inv_one, mul_one, Units.val_one]
    ring

/-- Proof of `C10b` (`lemma_4_1_surjection`). -/
theorem lemma_4_1_surjection_proved {F : Type*} [Field F] [CharZero F] (G : Subgroup (GroupH F))
    (h1 : Function.Surjective ((pr1 F).comp G.subtype))
    (h2 : Function.Surjective ((pr2 F).comp G.subtype)) :
    G = ⊤ := by
  have hN_nonempty : ∃ b₀ : F, b₀ ≠ 0 ∧ (⟨1, b₀⟩ : GroupH F) ∈ G := by
    by_contra htriv
    push Not at htriv
    have h1_inj : Function.Injective ((pr1 F).comp G.subtype) := by
      intro x y hxy
      have hmem : (x.1 * y.1⁻¹) ∈ G := mul_mem x.2 (inv_mem y.2)
      have ha : (x.1 * y.1⁻¹).a = 1 := by
        change x.1.a * y.1.a⁻¹ = 1
        have : x.1.a = y.1.a := hxy
        rw [this, mul_inv_cancel]
      have hb : (x.1 * y.1⁻¹).b = 0 := by
        by_contra hne
        have hmk : (⟨1, (x.1 * y.1⁻¹).b⟩ : GroupH F) = x.1 * y.1⁻¹ := by
          apply GroupH.ext
          · exact ha.symm
          · rfl
        exact htriv _ hne (hmk ▸ hmem)
      have hxy1 : x.1 * y.1⁻¹ = 1 := by
        apply GroupH.ext
        · exact ha
        · exact hb
      exact Subtype.ext (mul_inv_eq_one.mp hxy1)
    let e : G ≃* Matrix.GeneralLinearGroup (Fin 2) F :=
      MulEquiv.ofBijective ((pr1 F).comp G.subtype) ⟨h1_inj, h1⟩
    let ψ : Matrix.GeneralLinearGroup (Fin 2) F →* GroupGmGa F :=
      ((pr2 F).comp G.subtype).comp e.symm.toMonoidHom
    have hψ_surj : Function.Surjective ψ := h2.comp e.symm.surjective
    let ι : Matrix.SpecialLinearGroup (Fin 2) F →* Matrix.GeneralLinearGroup (Fin 2) F :=
      Matrix.SpecialLinearGroup.toGL
    have hψ_u : ∀ s : Matrix.SpecialLinearGroup (Fin 2) F, (ψ (ι s)).u = 1 := by
      let K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) :=
        { carrier := {s | (ψ (ι s)).u = 1}
          one_mem' := by simp
          mul_mem' := fun ha hb => by
            change (ψ (ι _)).u = 1
            simp only [map_mul, GroupGmGa.mul_u]
            rw [ha, hb, mul_one]
          inv_mem' := fun ha => by
            change (ψ (ι _)).u = 1
            simp only [map_inv, GroupGmGa.inv_u]
            rw [ha, inv_one] }
      have hcomm : commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≤ K := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        show (ψ (ι ⁅x, y⁆)).u = 1
        rw [map_commutatorElement, map_commutatorElement]
        exact gmGa_commutator_u_eq_one _ _
      rw [lemma_4_1_sl2_perfect_proved F, top_le_iff] at hcomm
      intro s
      have hs : s ∈ K := by rw [hcomm]; trivial
      exact hs
    have hψ_sl2 : ∀ s : Matrix.SpecialLinearGroup (Fin 2) F, ψ (ι s) = 1 := by
      let K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) := (ψ.comp ι).ker
      have hcomm : commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≤ K := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        show ψ (ι ⁅x, y⁆) = 1
        rw [map_commutatorElement, map_commutatorElement]
        exact gmGa_comm_of_u_eq_one (hψ_u x) (hψ_u y)
      rw [lemma_4_1_sl2_perfect_proved F, top_le_iff] at hcomm
      intro s
      have hs : s ∈ K := by rw [hcomm]; trivial
      exact hs
    have hgm_comm : ∀ x y : GroupGmGa F, x * y = y * x := by
      intro x y
      obtain ⟨g, rfl⟩ := hψ_surj x
      obtain ⟨h, rfl⟩ := hψ_surj y
      have hdet : (⁅g, h⁆.1 : Matrix (Fin 2) (Fin 2) F).det = 1 := by
        have h1 : (Matrix.GeneralLinearGroup.det ⁅g, h⁆ : Fˣ) = 1 := by
          simp only [commutatorElement_def, map_mul, map_inv]
          rw [mul_assoc, mul_assoc, mul_comm (Matrix.GeneralLinearGroup.det g)⁻¹,
            ← mul_assoc (Matrix.GeneralLinearGroup.det h), mul_inv_cancel, one_mul, mul_inv_cancel]
        exact congrArg Units.val h1
      let s : Matrix.SpecialLinearGroup (Fin 2) F := ⟨⁅g, h⁆.1, hdet⟩
      have hs : ι s = ⁅g, h⁆ := by
        ext i j
        rfl
      have hcomm1 : ⁅ψ g, ψ h⁆ = 1 := by
        rw [← map_commutatorElement, ← hs]
        exact hψ_sl2 s
      rw [commutatorElement_def] at hcomm1
      have hmul := congrArg (· * (ψ h * ψ g)) hcomm1
      simpa [mul_assoc] using hmul
    have h2 : (2 : F) ≠ 0 := by norm_num
    have hneq := hgm_comm ⟨Units.mk0 2 h2, 0⟩ ⟨1, 1⟩
    have hb_eq := congrArg GroupGmGa.b hneq
    simp at hb_eq
  obtain ⟨b₀, hb₀, hmem₀⟩ := hN_nonempty
  have hker : ∀ b : F, (⟨1, b⟩ : GroupH F) ∈ G := by
    intro b
    by_cases hb : b = 0
    · subst hb; exact G.one_mem
    · let A : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![b * b₀⁻¹, 0], ![0, 1]]
      have hdet : A.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp [A, hb, hb₀]
      let a : Matrix.GeneralLinearGroup (Fin 2) F :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
      obtain ⟨⟨⟨a', c⟩, hac⟩, ha_eq⟩ := h1 a
      have ha' : a' = a := ha_eq
      subst ha'
      have hconj : (⟨a, c⟩ : GroupH F) * ⟨1, b₀⟩ * (⟨a, c⟩ : GroupH F)⁻¹ = ⟨1, b⟩ := by
        apply GroupH.ext
        · simp [mul_assoc]
        · simp only [GroupH.mul_a, GroupH.mul_b, GroupH.inv_b, mul_one]
          have hda : a.det.val = b * b₀⁻¹ := by
            change A.det = b * b₀⁻¹
            rw [Matrix.det_fin_two]
            simp [A]
          rw [hda]
          field_simp [hb, hb₀]
          ring
      rw [← hconj]
      exact mul_mem (mul_mem hac hmem₀) (inv_mem hac)
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨⟨a', c⟩, hac⟩, ha_eq⟩ := h1 g.a
  have ha' : a' = g.a := ha_eq
  subst ha'
  have hg : (⟨1, g.b - c⟩ : GroupH F) * ⟨g.a, c⟩ = g := by
    apply GroupH.ext
    · simp
    · simp
  rw [← hg]
  exact mul_mem (hker (g.b - c)) hac

/-! ### C12a, C12b, C12c: Proposition 4.2 core steps -/

/-- Proof of `C12a` (`prop_4_2_unipotent_sl2_span`).
Note: `E, Fmat : Matrix (Fin 2) (Fin 2) F` are explicitly typed as matrices so `*`
elaborates as matrix multiplication rather than pointwise `Pi.instMul`. -/
theorem prop_4_2_unipotent_sl2_span_proved (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    let E : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![0, 0]]
    let Fmat : Matrix (Fin 2) (Fin 2) F := ![![0, 0], ![1, 0]]
    legendreU0 F ^ m = ![![1, 2 * (m : F)], ![0, 1]] ∧
      legendreU1 F ^ m = ![![1, 0], ![-2 * (m : F), 1]] ∧
      Submodule.span F ({E, Fmat, E * Fmat - Fmat * E} : Set (Matrix (Fin 2) (Fin 2) F)) =
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) := by
  intro E Fmat
  refine ⟨?_, ?_, ?_⟩
  · induction m with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      change ((Matrix.of ![![1, 2 * (k : F)], ![0, 1]]) * legendreU0 F) i j = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [legendreU0]
      ring
  · induction m with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      change ((Matrix.of ![![1, 0], ![-2 * (k : F), 1]]) * legendreU1 F) i j = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [legendreU1]
      ring
  · set Hmat : Matrix (Fin 2) (Fin 2) F := E * Fmat - Fmat * E
    have hH : Hmat = Matrix.of ![![1, 0], ![0, -1]] := by
      ext i j
      change (E * Fmat) i j - (Fmat * E) i j = _
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [E, Fmat]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro M (rfl | rfl | rfl)
      · change Matrix.trace E = 0
        rw [Matrix.trace_fin_two]; simp [E]
      · change Matrix.trace Fmat = 0
        rw [Matrix.trace_fin_two]; simp [Fmat]
      · change Matrix.trace Hmat = 0
        rw [hH, Matrix.trace_fin_two]; simp
    · intro M hM
      have htr : M 0 0 + M 1 1 = 0 := by
        have h : Matrix.trace M = 0 := hM
        rwa [Matrix.trace_fin_two] at h
      have hdecomp : M = M 0 1 • E + M 1 0 • Fmat + M 0 0 • Hmat := by
        rw [hH]
        ext i j
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.smul_apply]
        fin_cases i <;> fin_cases j <;> simp [E, Fmat]
        linear_combination htr
      rw [hdecomp]
      exact add_mem
        (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

/-- Proof of `C12b` (`prop_4_2_q_not_root_of_unity`). -/
theorem prop_4_2_q_not_root_of_unity_proved (q_x : ℂ) (q_seq : ℕ → ℂ)
    (hq : ‖q_x‖ < 1) (htend : Filter.Tendsto q_seq Filter.atTop (nhds q_x)) :
    ∀ᶠ k in Filter.atTop, ∀ N : ℕ, 1 ≤ N → q_seq k ^ N ≠ 1 := by
  have hnorm : ∀ᶠ k in Filter.atTop, ‖q_seq k‖ < 1 :=
    (htend.norm).eventually (gt_mem_nhds hq)
  filter_upwards [hnorm] with k hk N hN hpow
  have h1 : ‖q_seq k‖ ^ N = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hlt : ‖q_seq k‖ ^ N < 1 :=
    pow_lt_one₀ (norm_nonneg _) hk (by omega)
  linarith

/-- Proof of `C12c` (`prop_4_2_surjection_reduction`). -/
theorem prop_4_2_surjection_reduction_proved {F : Type*} [Field F] [CharZero F]
    (G2k : ℕ → Subgroup (GroupH F))
    (h1 : ∀ᶠ k in Filter.atTop, Function.Surjective ((pr1 F).comp (G2k k).subtype))
    (h2 : ∀ᶠ k in Filter.atTop, Function.Surjective ((pr2 F).comp (G2k k).subtype)) :
    ∀ᶠ k in Filter.atTop, G2k k = ⊤ := by
  filter_upwards [h1, h2] with k hk1 hk2
  exact lemma_4_1_surjection_proved (G2k k) hk1 hk2

end Proofs

end ModularSchanuel
