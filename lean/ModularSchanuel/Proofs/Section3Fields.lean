/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import ModularSchanuel.Proofs.Section3Legendre

@[expose] public section

/-!
# Section 3 Field Equivalences, Algebraic Closures, and Transcendence Degree Utilities

Unconditional pure-Mathlib proofs of:
- Core `Qbar` / `algClosureInC` / `trdegQbar` invariance and monotonicity lemmas,
- Lemma 3.1(2) exact field equality `ℚ̄(π, E₂, E₄, E₆) = ℚ̄(π, j, j', j'')` (`C05c`),
- Lemma 3.1(3) identical algebraic closures and transcendence degrees for `F₁, F₂, F₃`
  on Legendre models (`C06a`) and general short Weierstrass models (`C06b`),
- Remark 3.2 arbitrary-scaling lower bound with `g₂, g₃` adjoined (`C07`),
- Theorem 1.1 conditional reductions `F₁ ≥ 5 → eqs. (1)–(3)` (`C16a–C16c`).
-/

namespace ModularSchanuel.Proofs

open Complex UpperHalfPlane ModularForm EisensteinSeries
open scoped Cardinal

/-! ## Core `Qbar`, `algClosureInC`, and `trdegQbar` lemmas -/

lemma I_mem_Qbar : Complex.I ∈ Qbar := by
  rw [Qbar, mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have hcoeff : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).coeff 2 = 1 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rw [h0] at hcoeff
    norm_num at hcoeff
  · simp [Complex.I_sq]

lemma ratCast_mem_Qbar (r : ℚ) : (r : ℂ) ∈ Qbar := by
  exact (Qbar : IntermediateField ℚ ℂ).algebraMap_mem r

lemma mem_QbarAdjoin_of_mem_Qbar {S : Set ℂ} {x : ℂ} (hx : x ∈ Qbar) :
    x ∈ QbarAdjoin S := by
  exact (QbarAdjoin S).algebraMap_mem ⟨x, hx⟩

lemma mem_QbarAdjoin_of_mem {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    x ∈ QbarAdjoin S :=
  IntermediateField.subset_adjoin Qbar S hx

lemma ratCast_mem_QbarAdjoin {S : Set ℂ} (r : ℚ) : (r : ℂ) ∈ QbarAdjoin S :=
  mem_QbarAdjoin_of_mem_Qbar (ratCast_mem_Qbar r)

lemma ofNat_mem_QbarAdjoin {S : Set ℂ} (n : ℕ) : (n : ℂ) ∈ QbarAdjoin S := by
  simp

lemma theta_mem_QbarAdjoin_of_pi {S : Set ℂ} (hpi : (Real.pi : ℂ) ∈ QbarAdjoin S) :
    theta ∈ QbarAdjoin S := by
  unfold theta
  exact mul_mem (mul_mem (ofNat_mem_QbarAdjoin 2) hpi) (mem_QbarAdjoin_of_mem_Qbar I_mem_Qbar)

lemma pi_mem_QbarAdjoin_of_theta {S : Set ℂ} (hθ : theta ∈ QbarAdjoin S) :
    (Real.pi : ℂ) ∈ QbarAdjoin S := by
  have heq : (Real.pi : ℂ) = theta / (2 * Complex.I) := by
    unfold theta
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
  rw [heq]
  exact div_mem hθ (mul_mem (ofNat_mem_QbarAdjoin 2) (mem_QbarAdjoin_of_mem_Qbar I_mem_Qbar))

lemma isAlgebraic_of_mem {L : IntermediateField Qbar ℂ} {x : ℂ} (hx : x ∈ L) :
    IsAlgebraic L x := by
  simpa using (isAlgebraic_algebraMap (R := L) (A := ℂ) ⟨x, hx⟩)

lemma isAlgebraic_of_mem_algClosureInC {L : IntermediateField Qbar ℂ} {x : ℂ} :
    x ∈ algClosureInC L ↔ IsAlgebraic L x := by
  change x ∈ algebraicClosure L ℂ ↔ IsAlgebraic L x
  exact mem_algebraicClosure_iff

lemma algClosureInC_le_iff {L₁ L₂ : IntermediateField Qbar ℂ} :
    algClosureInC L₁ ≤ algClosureInC L₂ ↔ ∀ x ∈ L₁, IsAlgebraic L₂ x := by
  constructor
  · intro hle x hx
    exact isAlgebraic_of_mem_algClosureInC.mp (hle (isAlgebraic_of_mem_algClosureInC.mpr (isAlgebraic_of_mem hx)))
  · intro halg x hx
    rw [isAlgebraic_of_mem_algClosureInC] at hx ⊢
    let M : IntermediateField L₂ ℂ := algebraicClosure L₂ ℂ
    have hL1_le_M : (L₁ : Set ℂ) ⊆ (M : Set ℂ) := fun y hy =>
      (mem_algebraicClosure_iff (F := L₂) (E := ℂ)).mpr (halg y hy)
    let f : L₁ →+* M :=
      { toFun := fun y => ⟨y.1, hL1_le_M y.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hxM : IsAlgebraic M x := by
      obtain ⟨p, hp0, hpeval⟩ := hx
      refine ⟨p.map f, ?_, ?_⟩
      · intro hzero
        apply hp0
        ext n
        have hn := congr_arg (fun q : Polynomial M => (q.coeff n).1) hzero
        simpa [f] using hn
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap M ℂ).comp f = algebraMap L₁ ℂ := rfl
        rw [hcomp]
        exact hpeval
    exact (Algebra.IsAlgebraic.isAlgebraic_iff L₂ M).mpr hxM

lemma algClosureInC_adjoin_le_iff {S : Set ℂ} {L : IntermediateField Qbar ℂ} :
    algClosureInC (QbarAdjoin S) ≤ algClosureInC L ↔ ∀ x ∈ S, IsAlgebraic L x := by
  rw [algClosureInC_le_iff]
  constructor
  · intro h x hx
    exact h x (mem_QbarAdjoin_of_mem hx)
  · intro h x hx
    let M : IntermediateField Qbar ℂ := (algebraicClosure L ℂ).restrictScalars Qbar
    have hle : QbarAdjoin S ≤ M := by
      rw [QbarAdjoin, IntermediateField.adjoin_le_iff]
      intro s hs
      exact (mem_algebraicClosure_iff (F := L) (E := ℂ)).mpr (h s hs)
    exact (mem_algebraicClosure_iff (F := L) (E := ℂ)).mp (hle hx)

lemma isAlgebraic_of_pow_mem {L : IntermediateField Qbar ℂ} {x : ℂ} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n ∈ L) : IsAlgebraic L x := by
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩, ?_, ?_⟩
  · intro h0
    have hdeg : (Polynomial.X ^ n - Polynomial.C (⟨x ^ n, hx⟩ : L)).natDegree = n :=
      Polynomial.natDegree_X_pow_sub_C
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  · simp

lemma isAlgebraic_of_mem_adjoin_alg {L : IntermediateField Qbar ℂ} {S : Set ℂ}
    (hS : ∀ s ∈ S, IsAlgebraic L s) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin L S) : IsAlgebraic L x := by
  have hle : IntermediateField.adjoin L S ≤ algebraicClosure L ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    exact (mem_algebraicClosure_iff (F := L) (E := ℂ)).mpr (hS s hs)
  exact (mem_algebraicClosure_iff (F := L) (E := ℂ)).mp (hle hx)

lemma trdeg_eq_trdeg_algClosureInC (L : IntermediateField Qbar ℂ) :
    Algebra.trdeg Qbar L = Algebra.trdeg Qbar ((algebraicClosure L ℂ).restrictScalars Qbar) := by
  let M : IntermediateField Qbar ℂ := (algebraicClosure L ℂ).restrictScalars Qbar
  have hLleM : L ≤ M := fun x hx =>
    (mem_algebraicClosure_iff (F := L) (E := ℂ)).mpr (isAlgebraic_of_mem hx)
  let f : L →ₐ[Qbar] M := IntermediateField.inclusion hLleM
  have hf_inj : Function.Injective f := IntermediateField.inclusion_injective hLleM
  have hle1 : Algebra.trdeg Qbar L ≤ Algebra.trdeg Qbar M :=
    trdeg_le_of_injective f hf_inj
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis Qbar (A := L)
  have hB_card : #B = Algebra.trdeg Qbar L := hB.cardinalMk_eq_trdeg
  have hB_img_alg : Algebra.IsAlgebraic (Algebra.adjoin Qbar (f '' B)) M := by
    have hB_alg_L : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range (Subtype.val : B → L))) L :=
      hB.isAlgebraic
    have hrange_eq : Set.range (Subtype.val : B → L) = B := Subtype.range_coe
    rw [hrange_eq] at hB_alg_L
    -- Every element of `L` (viewed in `M`) is algebraic over `Algebra.adjoin Qbar (f '' B)`
    let K₀ : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar (Subtype.val '' B)
    have hL_alg_K0 : ∀ y ∈ L, IsAlgebraic K₀ y := by
      intro y hy
      obtain ⟨p, hp0, hpeval⟩ := hB_alg_L.1 ⟨y, hy⟩
      let g : Algebra.adjoin Qbar B →+* K₀ :=
        { toFun := fun u =>
            ⟨u.1.1, by
              have hu : u.1 ∈ Algebra.adjoin Qbar B := u.2
              refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
              · intro b hb
                exact IntermediateField.subset_adjoin Qbar _ ⟨b, hb, rfl⟩
              · intro r
                exact K₀.algebraMap_mem r
              · intro u1 u2 _ _ hu1 hu2
                exact add_mem hu1 hu2
              · intro u1 u2 _ _ hu1 hu2
                exact mul_mem hu1 hu2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      refine ⟨p.map g, ?_, ?_⟩
      · intro h0
        apply hp0
        ext n
        have hn := congr_arg (fun q : Polynomial K₀ => (q.coeff n).1) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
        have hn' : ((p.coeff n).1 : ℂ) = 0 := by simpa [g] using hn
        simpa using hn'
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap K₀ ℂ).comp g =
            (IntermediateField.val L).toRingHom.comp (algebraMap (Algebra.adjoin Qbar B) L) := rfl
        rw [hcomp]
        change Polynomial.eval₂ ((IntermediateField.val L).toRingHom.comp (algebraMap (Algebra.adjoin Qbar B) L))
          ((IntermediateField.val L).toRingHom ⟨y, hy⟩) p = 0
        rw [← Polynomial.hom_eval₂]
        have := congr_arg Subtype.val hpeval
        simpa [Polynomial.aeval_def] using this
    have hcl : algClosureInC L ≤ algClosureInC K₀ := algClosureInC_le_iff.mpr hL_alg_K0
    constructor
    intro m
    have hm_alg_K0 : IsAlgebraic K₀ m.1 :=
      isAlgebraic_of_mem_algClosureInC.mp (hcl m.2)
    have hm_alg_sub : IsAlgebraic (Algebra.adjoin Qbar (Subtype.val '' B)) m.1 :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := Qbar) (s := Subtype.val '' B)).mp hm_alg_K0
    obtain ⟨p, hp0, hpeval⟩ := hm_alg_sub
    have hmem_sub : ∀ y, y ∈ Algebra.adjoin Qbar (Subtype.val '' B) →
        ∃ hy : y ∈ M, (⟨y, hy⟩ : M) ∈ Algebra.adjoin Qbar (f '' B) := by
      intro y hy
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨hLleM b.2, Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩
      · intro r
        exact ⟨M.algebraMap_mem r, (Algebra.adjoin Qbar (f '' B)).algebraMap_mem r⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨add_mem hu1 hv1, add_mem hu2 hv2⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨mul_mem hu1 hv1, mul_mem hu2 hv2⟩
    let g₂ : Algebra.adjoin Qbar (Subtype.val '' B) →+* Algebra.adjoin Qbar (f '' B) :=
      { toFun := fun u => ⟨⟨u.1, (hmem_sub u.1 u.2).1⟩, (hmem_sub u.1 u.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map g₂, ?_, ?_⟩
    · intro h0
      apply hp0
      ext n
      have hn := congr_arg (fun q : Polynomial (Algebra.adjoin Qbar (f '' B)) => ((q.coeff n).1).1) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      have hn' : ((p.coeff n) : ℂ) = 0 := by simpa [g₂] using hn
      simpa using hn'
    · apply Subtype.ext
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (IntermediateField.val M).toRingHom.comp
          ((algebraMap (Algebra.adjoin Qbar (f '' B)) M).comp g₂) =
          algebraMap (Algebra.adjoin Qbar (Subtype.val '' B)) ℂ := rfl
      have hval := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin Qbar (f '' B)) M).comp g₂)
        (IntermediateField.val M).toRingHom m
      change (IntermediateField.val M).toRingHom
        (Polynomial.eval₂ ((algebraMap (Algebra.adjoin Qbar (f '' B)) M).comp g₂) m p) = 0
      rw [hval, hcomp]
      simpa [Polynomial.aeval_def] using hpeval
  have hle2 : Algebra.trdeg Qbar M ≤ Algebra.trdeg Qbar L := by
    have : Algebra.IsAlgebraic (Algebra.adjoin Qbar (f '' B)) M := hB_img_alg
    calc
      Algebra.trdeg Qbar M ≤ #(f '' B) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := Qbar) (A := M) (s := f '' B)
      _ = #B := Cardinal.mk_image_eq hf_inj
      _ = Algebra.trdeg Qbar L := hB_card
  exact le_antisymm hle1 hle2

lemma trdeg_le_of_algClosureInC_le {L₁ L₂ : IntermediateField Qbar ℂ}
    (h : algClosureInC L₁ ≤ algClosureInC L₂) :
    Algebra.trdeg Qbar L₁ ≤ Algebra.trdeg Qbar L₂ := by
  rw [trdeg_eq_trdeg_algClosureInC L₁, trdeg_eq_trdeg_algClosureInC L₂]
  have hle : (algebraicClosure L₁ ℂ).restrictScalars Qbar ≤
      (algebraicClosure L₂ ℂ).restrictScalars Qbar := fun x hx => h hx
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)

lemma trdeg_eq_of_algClosureInC_eq {L₁ L₂ : IntermediateField Qbar ℂ}
    (h : algClosureInC L₁ = algClosureInC L₂) :
    Algebra.trdeg Qbar L₁ = Algebra.trdeg Qbar L₂ :=
  le_antisymm (trdeg_le_of_algClosureInC_le (le_of_eq h))
    (trdeg_le_of_algClosureInC_le (le_of_eq h.symm))

lemma trdegQbar_mono {S₁ S₂ : Set ℂ} (h : S₁ ⊆ S₂) :
    trdegQbar S₁ ≤ trdegQbar S₂ := by
  have hle : QbarAdjoin S₁ ≤ QbarAdjoin S₂ := IntermediateField.adjoin.mono Qbar S₁ S₂ h
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)

lemma trdegQbar_le_cardinalMk (S : Set ℂ) :
    trdegQbar S ≤ #S := by
  let S' : Set (QbarAdjoin S) := Subtype.val ⁻¹' S
  have halg : Algebra.IsAlgebraic (Algebra.adjoin Qbar S') (QbarAdjoin S) := by
    constructor
    intro ⟨x, hx⟩
    have hx_alg : IsAlgebraic (Algebra.adjoin Qbar S) x :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := Qbar) (s := S)).mp (isAlgebraic_of_mem hx)
    obtain ⟨p, hp0, hpeval⟩ := hx_alg
    have hmem_sub : ∀ y, y ∈ Algebra.adjoin Qbar S →
        ∃ hy : y ∈ QbarAdjoin S, (⟨y, hy⟩ : QbarAdjoin S) ∈ Algebra.adjoin Qbar S' := by
      intro y hy
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · intro s hs
        exact ⟨mem_QbarAdjoin_of_mem hs, Algebra.subset_adjoin hs⟩
      · intro r
        exact ⟨(QbarAdjoin S).algebraMap_mem r, (Algebra.adjoin Qbar S').algebraMap_mem r⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨add_mem hu1 hv1, add_mem hu2 hv2⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        exact ⟨mul_mem hu1 hv1, mul_mem hu2 hv2⟩
    let g : Algebra.adjoin Qbar S →+* Algebra.adjoin Qbar S' :=
      { toFun := fun a => ⟨⟨a.1, (hmem_sub a.1 a.2).1⟩, (hmem_sub a.1 a.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map g, ?_, ?_⟩
    · intro h0
      apply hp0
      ext n
      have hn := congr_arg (fun q : Polynomial (Algebra.adjoin Qbar S') => ((q.coeff n).1).1) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      have hn' : ((p.coeff n) : ℂ) = 0 := by simpa [g] using hn
      simpa using hn'
    · apply Subtype.ext
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (IntermediateField.val (QbarAdjoin S)).toRingHom.comp
          ((algebraMap (Algebra.adjoin Qbar S') (QbarAdjoin S)).comp g) =
          algebraMap (Algebra.adjoin Qbar S) ℂ := rfl
      have hval := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin Qbar S') (QbarAdjoin S)).comp g)
        (IntermediateField.val (QbarAdjoin S)).toRingHom ⟨x, hx⟩
      change (IntermediateField.val (QbarAdjoin S)).toRingHom
        (Polynomial.eval₂ ((algebraMap (Algebra.adjoin Qbar S') (QbarAdjoin S)).comp g) ⟨x, hx⟩ p) = 0
      rw [hval, hcomp]
      simpa [Polynomial.aeval_def] using hpeval
  have : Algebra.IsAlgebraic (Algebra.adjoin Qbar S') (QbarAdjoin S) := halg
  have hle : trdegQbar S ≤ #S' :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := Qbar) (A := QbarAdjoin S) (s := S')
  refine hle.trans ?_
  have hinj : Function.Injective (fun x : S' => (⟨x.1.1, x.2⟩ : S)) := by
    intro a b h
    have hv : a.1.1 = b.1.1 := by simpa using congr_arg (fun s : S => s.1) h
    exact Subtype.ext (Subtype.ext hv)
  exact Cardinal.mk_le_of_injective hinj

lemma trdegQbar_insert_le_add_one (a : ℂ) (S : Set ℂ) :
    trdegQbar (insert a S) ≤ trdegQbar S + 1 := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis Qbar (A := QbarAdjoin S)
  have hB_card : #B = trdegQbar S := hB.cardinalMk_eq_trdeg
  let B' : Set ℂ := Subtype.val '' B
  have hB'_card : #B' = trdegQbar S := by
    rw [← hB_card]
    exact Cardinal.mk_image_eq Subtype.val_injective
  have hB_alg_S : Algebra.IsAlgebraic (Algebra.adjoin Qbar B) (QbarAdjoin S) := by
    have h1 := hB.isAlgebraic
    rwa [Subtype.range_coe] at h1
  let B'' : Set ℂ := insert a B'
  have hS_alg : ∀ x ∈ insert a S, IsAlgebraic (QbarAdjoin B'') x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxS
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (Set.mem_insert x B'))
    · have h1 : IsAlgebraic (Algebra.adjoin Qbar B) (⟨x, mem_QbarAdjoin_of_mem hxS⟩ : QbarAdjoin S) :=
        hB_alg_S.1 ⟨x, mem_QbarAdjoin_of_mem hxS⟩
      obtain ⟨p, hp0, hpeval⟩ := h1
      let g : Algebra.adjoin Qbar B →+* QbarAdjoin B'' :=
        { toFun := fun u =>
            ⟨u.1.1, by
              have hu : u.1 ∈ Algebra.adjoin Qbar B := u.2
              refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
              · intro b hb
                exact mem_QbarAdjoin_of_mem (Set.mem_insert_of_mem a ⟨b, hb, rfl⟩)
              · intro r
                exact (QbarAdjoin B'').algebraMap_mem r
              · intro u1 u2 _ _ hu1 hu2
                exact add_mem hu1 hu2
              · intro u1 u2 _ _ hu1 hu2
                exact mul_mem hu1 hu2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      refine ⟨p.map g, ?_, ?_⟩
      · intro h0
        apply hp0
        ext n
        have hn := congr_arg (fun q : Polynomial (QbarAdjoin B'') => (q.coeff n).1) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
        have hn' : ((p.coeff n).1 : ℂ) = 0 := by simpa [g] using hn
        simpa using hn'
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap (QbarAdjoin B'') ℂ).comp g =
            (IntermediateField.val (QbarAdjoin S)).toRingHom.comp
              (algebraMap (Algebra.adjoin Qbar B) (QbarAdjoin S)) := rfl
        rw [hcomp]
        change Polynomial.eval₂
          ((IntermediateField.val (QbarAdjoin S)).toRingHom.comp
            (algebraMap (Algebra.adjoin Qbar B) (QbarAdjoin S)))
          ((IntermediateField.val (QbarAdjoin S)).toRingHom ⟨x, mem_QbarAdjoin_of_mem hxS⟩) p = 0
        rw [← Polynomial.hom_eval₂]
        have := congr_arg Subtype.val hpeval
        simpa [Polynomial.aeval_def] using this
  have hcl : algClosureInC (QbarAdjoin (insert a S)) ≤ algClosureInC (QbarAdjoin B'') :=
    algClosureInC_adjoin_le_iff.mpr hS_alg
  calc
    trdegQbar (insert a S) ≤ trdegQbar B'' := trdeg_le_of_algClosureInC_le hcl
    _ ≤ #B'' := trdegQbar_le_cardinalMk B''
    _ ≤ #B' + 1 := Cardinal.mk_insert_le
    _ = trdegQbar S + 1 := by rw [hB'_card]

/-! ## Lemma 3.1(2), eq. (10): Exact field equality -/

theorem lemma_3_1_part2_field_eq_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} =
      QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
  have ⟨hjDeriv_eq, hjDeriv2_eq, hDj_eq, _, hD2j_eq⟩ := lemma_3_1_part2_derivatives_proved τ hreg
  have ⟨hE4_inv, hE6_inv, hE2_inv⟩ := lemma_3_1_part2_rational_inversion_proved τ hreg
  have hθ : theta ≠ 0 := theta_ne_zero
  apply le_antisymm
  · rw [QbarAdjoin, IntermediateField.adjoin_le_iff]
    set R := QbarAdjoin {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ}
    have hpi : (Real.pi : ℂ) ∈ R := mem_QbarAdjoin_of_mem (by simp)
    have hj : jInvariant τ ∈ R := mem_QbarAdjoin_of_mem (by simp)
    have hj' : jDeriv τ ∈ R := mem_QbarAdjoin_of_mem (by simp)
    have hj'' : jDeriv2 τ ∈ R := mem_QbarAdjoin_of_mem (by simp)
    have hθR : theta ∈ R := theta_mem_QbarAdjoin_of_pi hpi
    have hDj : jLogDeriv τ ∈ R := by
      have : jLogDeriv τ = jDeriv τ / theta := by rw [hjDeriv_eq]; field_simp [hθ]
      rw [this]
      exact div_mem hj' hθR
    have hD2j : jLogDeriv2 τ ∈ R := by
      have : jLogDeriv2 τ = jDeriv2 τ / theta ^ 2 := by rw [hjDeriv2_eq]; field_simp [hθ]
      rw [this]
      exact div_mem hj'' (pow_mem hθR 2)
    have hE4R : ModularForm.E₄ τ ∈ R := by
      rw [hE4_inv]
      exact div_mem (pow_mem hDj 2)
        (mul_mem hj (sub_mem hj (ofNat_mem_QbarAdjoin 1728)))
    have hE6R : ModularForm.E₆ τ ∈ R := by
      rw [hE6_inv]
      exact mul_mem (neg_mem (div_mem hDj hj)) hE4R
    have hE2R : EisensteinSeries.E2 τ ∈ R := by
      rw [hE2_inv]
      refine mul_mem (div_mem (ofNat_mem_QbarAdjoin 6) hDj) (sub_mem hD2j ?_)
      refine mul_mem (div_mem ?_ ?_) (pow_mem hDj 2)
      · exact sub_mem (mul_mem (ofNat_mem_QbarAdjoin 7) hj) (ofNat_mem_QbarAdjoin 6912)
      · exact mul_mem (mul_mem (ofNat_mem_QbarAdjoin 6) hj)
          (sub_mem hj (ofNat_mem_QbarAdjoin 1728))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hpi
    · exact hE2R
    · exact hE4R
    · exact hE6R
  · rw [QbarAdjoin, IntermediateField.adjoin_le_iff]
    set L := QbarAdjoin {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ}
    have hpi : (Real.pi : ℂ) ∈ L := mem_QbarAdjoin_of_mem (by simp)
    have hE2 : EisensteinSeries.E2 τ ∈ L := mem_QbarAdjoin_of_mem (by simp)
    have hE4 : ModularForm.E₄ τ ∈ L := mem_QbarAdjoin_of_mem (by simp)
    have hE6 : ModularForm.E₆ τ ∈ L := mem_QbarAdjoin_of_mem (by simp)
    have hθL : theta ∈ L := theta_mem_QbarAdjoin_of_pi hpi
    have hjL : jInvariant τ ∈ L := by
      unfold jInvariant
      exact div_mem (mul_mem (ofNat_mem_QbarAdjoin 1728) (pow_mem hE4 3))
        (sub_mem (pow_mem hE4 3) (pow_mem hE6 2))
    have hDjL : jLogDeriv τ ∈ L := by
      rw [hDj_eq]
      exact mul_mem (neg_mem (div_mem hE6 hE4)) hjL
    have hD2jL : jLogDeriv2 τ ∈ L := by
      rw [hD2j_eq]
      refine add_mem (mul_mem (mul_mem (div_mem (one_mem L) (ofNat_mem_QbarAdjoin 6)) hE2) hDjL) ?_
      refine mul_mem (div_mem ?_ ?_) (pow_mem hDjL 2)
      · exact sub_mem (mul_mem (ofNat_mem_QbarAdjoin 7) hjL) (ofNat_mem_QbarAdjoin 6912)
      · exact mul_mem (mul_mem (ofNat_mem_QbarAdjoin 6) hjL)
          (sub_mem hjL (ofNat_mem_QbarAdjoin 1728))
    have hj'L : jDeriv τ ∈ L := by
      rw [hjDeriv_eq]
      exact mul_mem hθL hDjL
    have hj''L : jDeriv2 τ ∈ L := by
      rw [hjDeriv2_eq]
      exact mul_mem (pow_mem hθL 2) hD2jL
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hpi
    · exact hjL
    · exact hj'L
    · exact hj''L

/-! ## Lemma 3.1(3) and Remark 3.2 -/

lemma QbarAdjoin_gensF2_eq_gensF3 (τ : UpperHalfPlane) (hreg : NonCMRegularity τ) :
    QbarAdjoin (gensF2 τ) = QbarAdjoin (gensF3 τ) := by
  have hbase := lemma_3_1_part2_field_eq_proved τ hreg
  have h1 : gensF2 τ = {nome τ, (τ : ℂ)} ∪
      {(Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ} := by
    ext x; simp only [gensF2, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h2 : gensF3 τ = {nome τ, (τ : ℂ)} ∪
      {(Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ} := by
    ext x; simp only [gensF3, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  unfold QbarAdjoin
  rw [h1, h2, IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  congr 1

lemma gensF2_le_weierstrass_field (τ : UpperHalfPlane) (L : OrientedLattice τ) :
    QbarAdjoin (gensF2 τ) ≤ QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} := by
  rw [QbarAdjoin, IntermediateField.adjoin_le_iff]
  set K := QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}
  have hg2 : L.g₂ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hg3 : L.g₃ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hq : nome τ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hω1 : L.ω₁ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hω2 : L.ω₂ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hη1 : L.η₁ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hη2 : L.η₂ ∈ K := mem_QbarAdjoin_of_mem (by simp)
  have hτ : (τ : ℂ) ∈ K := by
    rw [← L.ratio_eq]
    exact div_mem hω2 hω1
  have hθ : theta ∈ K := by
    rw [← L.legendre_rel]
    exact sub_mem (mul_mem hη1 hω2) (mul_mem hη2 hω1)
  have hpi : (Real.pi : ℂ) ∈ K := pi_mem_QbarAdjoin_of_theta hθ
  have ⟨_, hE2_eq, hE4_eq, hE6_eq⟩ := lemma_3_1_part1_proved L
  have hE2 : EisensteinSeries.E2 τ ∈ K := by
    rw [hE2_eq]
    exact mul_mem (neg_mem (ofNat_mem_QbarAdjoin 12))
      (div_mem (mul_mem hω1 hη1) (pow_mem hθ 2))
  have hE4 : ModularForm.E₄ τ ∈ K := by
    rw [hE4_eq]
    exact mul_mem (mul_mem (ofNat_mem_QbarAdjoin 12) hg2) (pow_mem (div_mem hω1 hθ) 4)
  have hE6 : ModularForm.E₆ τ ∈ K := by
    rw [hE6_eq]
    exact mul_mem (mul_mem (neg_mem (ofNat_mem_QbarAdjoin 216)) hg3) (pow_mem (div_mem hω1 hθ) 6)
  intro x hx
  simp only [gensF2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq
  · exact hτ
  · exact hpi
  · exact hE2
  · exact hE4
  · exact hE6

theorem remark_3_2_arbitrary_scaling_proved (τ : UpperHalfPlane) (_hreg : NonCMRegularity τ)
    (L : OrientedLattice τ) :
    trdegQbar (gensF2 τ) ≤ trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      ((5 : Cardinal) ≤ trdegQbar (gensF2 τ) →
        (5 : Cardinal) ≤ trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) := by
  have hle := gensF2_le_weierstrass_field τ L
  have htr : trdegQbar (gensF2 τ) ≤ trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} :=
    trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion_injective hle)
  exact ⟨htr, fun h5 => h5.trans htr⟩

theorem lemma_3_1_part3_legendre_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (M : LegendreModel τ) :
    algClosureInC (QbarAdjoin (gensF1 M)) = algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      algClosureInC (QbarAdjoin (gensF2 τ)) = algClosureInC (QbarAdjoin (gensF3 τ)) ∧
      trdegQbar (gensF1 M) = trdegQbar (gensF2 τ) ∧
      trdegQbar (gensF2 τ) = trdegQbar (gensF3 τ) := by
  have hF23 : QbarAdjoin (gensF2 τ) = QbarAdjoin (gensF3 τ) :=
    QbarAdjoin_gensF2_eq_gensF3 τ hreg
  have hcl23 : algClosureInC (QbarAdjoin (gensF2 τ)) = algClosureInC (QbarAdjoin (gensF3 τ)) := by
    rw [hF23]
  -- F₂ ⊆ F₁
  have hF2_le_F1 : QbarAdjoin (gensF2 τ) ≤ QbarAdjoin (gensF1 M) := by
    have hg2_F1 : M.g₂ ∈ QbarAdjoin (gensF1 M) := by
      rw [M.g₂_legendre]
      unfold legendreG2
      have hlam : M.lam ∈ QbarAdjoin (gensF1 M) := mem_QbarAdjoin_of_mem (by simp [gensF1])
      exact mul_mem (div_mem (ofNat_mem_QbarAdjoin 4) (ofNat_mem_QbarAdjoin 3))
        (add_mem (sub_mem (pow_mem hlam 2) hlam) (one_mem _))
    have hg3_F1 : M.g₃ ∈ QbarAdjoin (gensF1 M) := by
      rw [M.g₃_legendre]
      unfold legendreG3
      have hlam : M.lam ∈ QbarAdjoin (gensF1 M) := mem_QbarAdjoin_of_mem (by simp [gensF1])
      refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_
      · exact div_mem (ofNat_mem_QbarAdjoin 4) (ofNat_mem_QbarAdjoin 27)
      · exact sub_mem (mul_mem (ofNat_mem_QbarAdjoin 2) hlam) (one_mem _)
      · exact add_mem hlam (one_mem _)
      · exact sub_mem hlam (ofNat_mem_QbarAdjoin 2)
    have hW_le : QbarAdjoin {M.g₂, M.g₃, nome τ, M.ω₁, M.ω₂, M.η₁, M.η₂} ≤
        QbarAdjoin (gensF1 M) := by
      rw [QbarAdjoin, IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hg2_F1
      · exact hg3_F1
      · exact mem_QbarAdjoin_of_mem (by simp [gensF1])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF1])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF1])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF1])
      · exact mem_QbarAdjoin_of_mem (by simp [gensF1])
    exact (gensF2_le_weierstrass_field τ M.toOrientedLattice).trans hW_le
  -- Every generator of F₁ is algebraic over F₂
  have hcl1_le_2 : algClosureInC (QbarAdjoin (gensF1 M)) ≤ algClosureInC (QbarAdjoin (gensF2 τ)) := by
    rw [algClosureInC_adjoin_le_iff]
    set F₂ := QbarAdjoin (gensF2 τ)
    have hq : nome τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hτ : (τ : ℂ) ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hpi : (Real.pi : ℂ) ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE2 : EisensteinSeries.E2 τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE4 : ModularForm.E₄ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE6 : ModularForm.E₆ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hθF2 : theta ∈ F₂ := theta_mem_QbarAdjoin_of_pi hpi
    have hjF2 : jInvariant τ ∈ F₂ := by
      unfold jInvariant
      exact div_mem (mul_mem (ofNat_mem_QbarAdjoin 1728) (pow_mem hE4 3))
        (sub_mem (pow_mem hE4 3) (pow_mem hE6 2))
    -- λ is algebraic over F₂ (degree 6)
    have hlam_alg : IsAlgebraic F₂ M.lam := by
      let jF : F₂ := ⟨jInvariant τ, hjF2⟩
      let P : Polynomial F₂ :=
        Polynomial.C (256 : F₂) * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C jF * (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2)
      refine ⟨P, ?_, ?_⟩
      · intro h0
        have hcoeff6 : P.coeff 6 = 256 := by
          dsimp [P]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have h1 : ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial F₂) ^ 3).coeff 6 = 1 := by
            have hexp : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial F₂) ^ 3 =
                Polynomial.X ^ 6 - Polynomial.C 3 * Polynomial.X ^ 5 +
                Polynomial.C 6 * Polynomial.X ^ 4 - Polynomial.C 7 * Polynomial.X ^ 3 +
                Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
              simp only [map_ofNat]; ring
            rw [hexp]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
          have h2 : (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 : Polynomial F₂).coeff 6 = 0 := by
            have hexp : (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 : Polynomial F₂) =
                Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
              simp only [map_ofNat]; ring
            rw [hexp]
            simp [Polynomial.coeff_X_pow]
          rw [h1, h2]
          ring
        rw [h0, Polynomial.coeff_zero] at hcoeff6
        have hval : (0 : ℂ) = 256 := congr_arg Subtype.val hcoeff6
        norm_num at hval
      · have hden : M.lam ^ 2 * (1 - M.lam) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 M.lam_ne_zero)
            (pow_ne_zero 2 (sub_ne_zero.mpr M.lam_ne_one.symm))
        have hjeq := M.j_eq
        unfold legendreJ at hjeq
        have hmul := (div_eq_iff hden).mp hjeq
        simp only [P, jF, map_sub, map_mul, map_pow, map_add, map_one,
          Polynomial.aeval_C, Polynomial.aeval_X]
        change (256 : ℂ) * (M.lam ^ 2 - M.lam + 1) ^ 3 -
            jInvariant τ * (M.lam ^ 2 * (1 - M.lam) ^ 2) = 0
        linear_combination hmul
    -- ω₁ is algebraic over F₂(λ), hence over F₂
    have hg2_ne : legendreG2 M.lam ≠ 0 :=
      (sec3_legendre_exclusions_proved τ hreg M).2.2.2.2.1
    have hω1_pow4_eq : M.ω₁ ^ 4 = theta ^ 4 * ModularForm.E₄ τ / (12 * legendreG2 M.lam) := by
      have hE4_eq := (lemma_3_1_part1_proved M.toOrientedLattice).2.2.1
      rw [M.g₂_legendre] at hE4_eq
      have hθ : theta ≠ 0 := theta_ne_zero
      rw [eq_div_iff (mul_ne_zero (by norm_num) hg2_ne)]
      field_simp [hθ] at hE4_eq
      linear_combination -hE4_eq
    let F₂lam : IntermediateField F₂ ℂ := IntermediateField.adjoin F₂ {M.lam}
    have hω1_pow4_mem : M.ω₁ ^ 4 ∈ F₂lam := by
      rw [hω1_pow4_eq]
      have hlam_mem : M.lam ∈ F₂lam := IntermediateField.subset_adjoin F₂ _ (Set.mem_singleton _)
      have hg2_mem : legendreG2 M.lam ∈ F₂lam := by
        unfold legendreG2
        exact mul_mem (div_mem (F₂lam.algebraMap_mem 4) (F₂lam.algebraMap_mem 3))
          (add_mem (sub_mem (pow_mem hlam_mem 2) hlam_mem) (one_mem _))
      exact div_mem (mul_mem (pow_mem (F₂lam.algebraMap_mem ⟨theta, hθF2⟩) 4)
        (F₂lam.algebraMap_mem ⟨ModularForm.E₄ τ, hE4⟩))
        (mul_mem (F₂lam.algebraMap_mem 12) hg2_mem)
    have hω1_alg_F2lam : IsAlgebraic F₂lam M.ω₁ := by
      refine ⟨Polynomial.X ^ 4 - Polynomial.C ⟨M.ω₁ ^ 4, hω1_pow4_mem⟩, ?_, ?_⟩
      · intro h0
        have hdeg : (Polynomial.X ^ 4 - Polynomial.C (⟨M.ω₁ ^ 4, hω1_pow4_mem⟩ : F₂lam)).natDegree = 4 :=
          Polynomial.natDegree_X_pow_sub_C
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      · simp
    have hF2lam_alg : Algebra.IsAlgebraic F₂ F₂lam := by
      have hle : F₂lam ≤ algebraicClosure F₂ ℂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs
        rw [Set.mem_singleton_iff.mp hs]
        exact (mem_algebraicClosure_iff (F := F₂) (E := ℂ)).mpr hlam_alg
      constructor
      intro y
      have hy_alg : IsAlgebraic F₂ y.1 := (mem_algebraicClosure_iff (F := F₂) (E := ℂ)).mp (hle y.2)
      exact (isAlgebraic_algHom_iff (IntermediateField.val F₂lam) Subtype.val_injective (a := y)).mp hy_alg
    have : Algebra.IsAlgebraic F₂ F₂lam := hF2lam_alg
    have hω1_alg : IsAlgebraic F₂ M.ω₁ :=
      (Algebra.IsAlgebraic.isAlgebraic_iff F₂ F₂lam).mpr hω1_alg_F2lam
    have hmem_alg : ∀ x ∈ IntermediateField.adjoin F₂ ({M.lam, M.ω₁} : Set ℂ), IsAlgebraic F₂ x := by
      refine fun x hx => isAlgebraic_of_mem_adjoin_alg ?_ hx
      intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · exact hlam_alg
      · rw [Set.mem_singleton_iff.mp hs']; exact hω1_alg
    set E := IntermediateField.adjoin F₂ ({M.lam, M.ω₁} : Set ℂ)
    have hω1_E : M.ω₁ ∈ E := IntermediateField.subset_adjoin F₂ _ (by simp)
    have hω2_E : M.ω₂ ∈ E := by
      have : M.ω₂ = (τ : ℂ) * M.ω₁ := by
        have := M.ratio_eq
        field_simp [M.ω₁_ne_zero] at this
        linear_combination this
      rw [this]
      exact mul_mem (E.algebraMap_mem ⟨(τ : ℂ), hτ⟩) hω1_E
    have hη1_E : M.η₁ ∈ E := by
      rw [M.η₁_homog]
      exact mul_mem (inv_mem hω1_E)
        (mul_mem (mul_mem (neg_mem (div_mem (one_mem E) (E.algebraMap_mem 12)))
          (pow_mem (E.algebraMap_mem ⟨theta, hθF2⟩) 2))
          (E.algebraMap_mem ⟨EisensteinSeries.E2 τ, hE2⟩))
    have hη2_E : M.η₂ ∈ E := by
      have : M.η₂ = (M.η₁ * M.ω₂ - theta) / M.ω₁ := by
        rw [eq_div_iff M.ω₁_ne_zero]
        linear_combination -M.legendre_rel
      rw [this]
      exact div_mem (sub_mem (mul_mem hη1_E hω2_E) (E.algebraMap_mem ⟨theta, hθF2⟩)) hω1_E
    intro x hx
    simp only [gensF1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlam_alg
    · exact isAlgebraic_of_mem hq
    · exact hω1_alg
    · exact hmem_alg _ hω2_E
    · exact hmem_alg _ hη1_E
    · exact hmem_alg _ hη2_E
  have hcl2_le_1 : algClosureInC (QbarAdjoin (gensF2 τ)) ≤ algClosureInC (QbarAdjoin (gensF1 M)) :=
    algClosureInC_le_iff.mpr fun x hx => isAlgebraic_of_mem (hF2_le_F1 hx)
  have hcl12 : algClosureInC (QbarAdjoin (gensF1 M)) = algClosureInC (QbarAdjoin (gensF2 τ)) :=
    le_antisymm hcl1_le_2 hcl2_le_1
  exact ⟨hcl12, hcl23, trdeg_eq_of_algClosureInC_eq hcl12, trdeg_eq_of_algClosureInC_eq hcl23⟩

theorem lemma_3_1_part3_general_weierstrass_proved (τ : UpperHalfPlane) (hreg : NonCMRegularity τ)
    (L : OrientedLattice τ) (halg : IsAlgOverQJ L) :
    algClosureInC (QbarAdjoin {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) =
        algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      algClosureInC (QbarAdjoin {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂}) =
        algClosureInC (QbarAdjoin (gensF2 τ)) ∧
      trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} =
        trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} = trdegQbar (gensF2 τ) := by
  set S_g := ({L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} : Set ℂ)
  set S_j := ({jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} : Set ℂ)
  set F₂ := QbarAdjoin (gensF2 τ)
  set K_g := QbarAdjoin S_g
  set K_j := QbarAdjoin S_j
  -- Helper: any element algebraic over ℚ(j(τ)) is algebraic over any `K` containing `j(τ)`
  have lift_alg_over_QJ : ∀ (K : IntermediateField Qbar ℂ), jInvariant τ ∈ K →
      ∀ x : ℂ, IsAlgebraic (IntermediateField.adjoin ℚ ({jInvariant τ} : Set ℂ)) x →
        IsAlgebraic K x := by
    intro K hjK x ⟨p, hp0, hpeval⟩
    let f : IntermediateField.adjoin ℚ ({jInvariant τ} : Set ℂ) →+* K :=
      { toFun := fun y =>
          ⟨y.1, by
            have hle : IntermediateField.adjoin ℚ ({jInvariant τ} : Set ℂ) ≤ K.restrictScalars ℚ := by
              rw [IntermediateField.adjoin_le_iff]
              intro s hs
              rw [Set.mem_singleton_iff.mp hs]
              exact hjK
            exact hle y.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map f, ?_, ?_⟩
    · intro h0
      apply hp0
      ext n
      have hn := congr_arg (fun q : Polynomial K => (q.coeff n).1) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      have hn' : ((p.coeff n) : ℂ) = 0 := by simpa [f] using hn
      simpa using hn'
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap K ℂ).comp f = algebraMap _ ℂ := rfl
      rw [hcomp]
      exact hpeval
  -- 1. `algClosureInC K_g ≤ algClosureInC K_j`
  have hcl_g_le_j : algClosureInC K_g ≤ algClosureInC K_j := by
    rw [algClosureInC_adjoin_le_iff]
    have hjKj : jInvariant τ ∈ K_j := mem_QbarAdjoin_of_mem (by simp [S_j])
    intro x hx
    simp only [S_g, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lift_alg_over_QJ K_j hjKj L.g₂ halg.1
    · exact lift_alg_over_QJ K_j hjKj L.g₃ halg.2
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (by simp [S_j]))
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (by simp [S_j]))
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (by simp [S_j]))
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (by simp [S_j]))
    · exact isAlgebraic_of_mem (mem_QbarAdjoin_of_mem (by simp [S_j]))
  -- 2. `algClosureInC F₂ ≤ algClosureInC K_g`
  have hcl_F2_le_g : algClosureInC F₂ ≤ algClosureInC K_g :=
    algClosureInC_le_iff.mpr fun x hx =>
      isAlgebraic_of_mem (gensF2_le_weierstrass_field τ L hx)
  -- 3. `algClosureInC K_j ≤ algClosureInC F₂` and `algClosureInC K_g ≤ algClosureInC F₂`
  have hcl_g_le_F2 : algClosureInC K_g ≤ algClosureInC F₂ := by
    rw [algClosureInC_adjoin_le_iff]
    have hq : nome τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hτ : (τ : ℂ) ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hpi : (Real.pi : ℂ) ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE2 : EisensteinSeries.E2 τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE4 : ModularForm.E₄ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hE6 : ModularForm.E₆ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
    have hθF2 : theta ∈ F₂ := theta_mem_QbarAdjoin_of_pi hpi
    have hjF2 : jInvariant τ ∈ F₂ := by
      unfold jInvariant
      exact div_mem (mul_mem (ofNat_mem_QbarAdjoin 1728) (pow_mem hE4 3))
        (sub_mem (pow_mem hE4 3) (pow_mem hE6 2))
    have hg2_alg : IsAlgebraic F₂ L.g₂ := lift_alg_over_QJ F₂ hjF2 L.g₂ halg.1
    have hg3_alg : IsAlgebraic F₂ L.g₃ := lift_alg_over_QJ F₂ hjF2 L.g₃ halg.2
    have hg2_ne : L.g₂ ≠ 0 := by
      have hE4_eq := (lemma_3_1_part1_proved L).2.2.1
      intro h0
      rw [h0, mul_zero, zero_mul] at hE4_eq
      exact hreg.E₄_ne_zero hE4_eq
    have hω1_pow4_eq : L.ω₁ ^ 4 = theta ^ 4 * ModularForm.E₄ τ / (12 * L.g₂) := by
      have hE4_eq := (lemma_3_1_part1_proved L).2.2.1
      have hθ : theta ≠ 0 := theta_ne_zero
      rw [eq_div_iff (mul_ne_zero (by norm_num) hg2_ne)]
      field_simp [hθ] at hE4_eq
      linear_combination -hE4_eq
    let F₂g2 : IntermediateField F₂ ℂ := IntermediateField.adjoin F₂ {L.g₂}
    have hω1_pow4_mem : L.ω₁ ^ 4 ∈ F₂g2 := by
      rw [hω1_pow4_eq]
      exact div_mem
        (mul_mem (pow_mem (F₂g2.algebraMap_mem ⟨theta, hθF2⟩) 4)
          (F₂g2.algebraMap_mem ⟨ModularForm.E₄ τ, hE4⟩))
        (mul_mem (F₂g2.algebraMap_mem 12) (IntermediateField.subset_adjoin F₂ _ (Set.mem_singleton _)))
    have hω1_alg_F2g2 : IsAlgebraic F₂g2 L.ω₁ := by
      refine ⟨Polynomial.X ^ 4 - Polynomial.C ⟨L.ω₁ ^ 4, hω1_pow4_mem⟩, ?_, ?_⟩
      · intro h0
        have hdeg : (Polynomial.X ^ 4 - Polynomial.C (⟨L.ω₁ ^ 4, hω1_pow4_mem⟩ : F₂g2)).natDegree = 4 :=
          Polynomial.natDegree_X_pow_sub_C
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      · simp
    have hF2g2_alg : Algebra.IsAlgebraic F₂ F₂g2 := by
      have hle : F₂g2 ≤ algebraicClosure F₂ ℂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs
        rw [Set.mem_singleton_iff.mp hs]
        exact (mem_algebraicClosure_iff (F := F₂) (E := ℂ)).mpr hg2_alg
      constructor
      intro y
      have hy_alg : IsAlgebraic F₂ y.1 := (mem_algebraicClosure_iff (F := F₂) (E := ℂ)).mp (hle y.2)
      exact (isAlgebraic_algHom_iff (IntermediateField.val F₂g2) Subtype.val_injective (a := y)).mp hy_alg
    have : Algebra.IsAlgebraic F₂ F₂g2 := hF2g2_alg
    have hω1_alg : IsAlgebraic F₂ L.ω₁ :=
      (Algebra.IsAlgebraic.isAlgebraic_iff F₂ F₂g2).mpr hω1_alg_F2g2
    set E := IntermediateField.adjoin F₂ ({L.g₂, L.ω₁} : Set ℂ)
    have hmem_alg : ∀ x ∈ E, IsAlgebraic F₂ x := by
      refine fun x hx => isAlgebraic_of_mem_adjoin_alg ?_ hx
      intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · exact hg2_alg
      · rw [Set.mem_singleton_iff.mp hs']; exact hω1_alg
    have hω1_E : L.ω₁ ∈ E := IntermediateField.subset_adjoin F₂ _ (by simp)
    have hω2_E : L.ω₂ ∈ E := by
      have : L.ω₂ = (τ : ℂ) * L.ω₁ := by
        have := L.ratio_eq
        field_simp [L.ω₁_ne_zero] at this
        linear_combination this
      rw [this]
      exact mul_mem (E.algebraMap_mem ⟨(τ : ℂ), hτ⟩) hω1_E
    have hη1_E : L.η₁ ∈ E := by
      rw [L.η₁_homog]
      exact mul_mem (inv_mem hω1_E)
        (mul_mem (mul_mem (neg_mem (div_mem (one_mem E) (E.algebraMap_mem 12)))
          (pow_mem (E.algebraMap_mem ⟨theta, hθF2⟩) 2))
          (E.algebraMap_mem ⟨EisensteinSeries.E2 τ, hE2⟩))
    have hη2_E : L.η₂ ∈ E := by
      have : L.η₂ = (L.η₁ * L.ω₂ - theta) / L.ω₁ := by
        rw [eq_div_iff L.ω₁_ne_zero]
        linear_combination -L.legendre_rel
      rw [this]
      exact div_mem (sub_mem (mul_mem hη1_E hω2_E) (E.algebraMap_mem ⟨theta, hθF2⟩)) hω1_E
    intro x hx
    simp only [S_g, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg2_alg
    · exact hg3_alg
    · exact isAlgebraic_of_mem hq
    · exact hω1_alg
    · exact hmem_alg _ hω2_E
    · exact hmem_alg _ hη1_E
    · exact hmem_alg _ hη2_E
  have hcl_j_le_F2 : algClosureInC K_j ≤ algClosureInC F₂ := by
    rw [algClosureInC_adjoin_le_iff]
    have hjF2 : jInvariant τ ∈ F₂ := by
      unfold jInvariant
      have hE4 : ModularForm.E₄ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
      have hE6 : ModularForm.E₆ τ ∈ F₂ := mem_QbarAdjoin_of_mem (by simp [gensF2])
      exact div_mem (mul_mem (ofNat_mem_QbarAdjoin 1728) (pow_mem hE4 3))
        (sub_mem (pow_mem hE4 3) (pow_mem hE6 2))
    intro x hx
    simp only [S_j, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isAlgebraic_of_mem hjF2
    · exact (algClosureInC_le_iff.mp hcl_g_le_F2) _ (mem_QbarAdjoin_of_mem (by simp [S_g]))
    · exact (algClosureInC_le_iff.mp hcl_g_le_F2) _ (mem_QbarAdjoin_of_mem (by simp [S_g]))
    · exact (algClosureInC_le_iff.mp hcl_g_le_F2) _ (mem_QbarAdjoin_of_mem (by simp [S_g]))
    · exact (algClosureInC_le_iff.mp hcl_g_le_F2) _ (mem_QbarAdjoin_of_mem (by simp [S_g]))
    · exact (algClosureInC_le_iff.mp hcl_g_le_F2) _ (mem_QbarAdjoin_of_mem (by simp [S_g]))
  have hcl_g_eq_F2 : algClosureInC K_g = algClosureInC F₂ :=
    le_antisymm hcl_g_le_F2 hcl_F2_le_g
  have hcl_j_eq_F2 : algClosureInC K_j = algClosureInC F₂ :=
    le_antisymm hcl_j_le_F2 (hcl_F2_le_g.trans hcl_g_le_j)
  have htr_g : trdegQbar S_g = trdegQbar (gensF2 τ) := trdeg_eq_of_algClosureInC_eq hcl_g_eq_F2
  have htr_j : trdegQbar S_j = trdegQbar (gensF2 τ) := trdeg_eq_of_algClosureInC_eq hcl_j_eq_F2
  exact ⟨hcl_g_eq_F2, hcl_j_eq_F2, htr_g.trans htr_j.symm, htr_j⟩

/-! ## Theorem 1.1 conditional reductions from `trdeg_{Qbar} F₁ ≥ 5` (`C16a–C16c`) -/

theorem theorem_1_1_eq1_of_F1_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M)) :
    (5 : Cardinal) ≤ trdegQbar (gensF2 τ) := by
  have heq := (lemma_3_1_part3_legendre_proved τ hreg M).2.2.1
  rwa [← heq]

theorem theorem_1_1_eq2_of_F1_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M)) :
    (5 : Cardinal) ≤ trdegQbar (gensF3 τ) := by
  have ⟨_, _, h12, h23⟩ := lemma_3_1_part3_legendre_proved τ hreg M
  rwa [← h23, ← h12]

theorem theorem_1_1_eq3_of_F1_proved (τ : UpperHalfPlane) (_hncm : IsNonCM τ)
    (hreg : NonCMRegularity τ) (M : LegendreModel τ)
    (hF1 : (5 : Cardinal) ≤ trdegQbar (gensF1 M))
    (L : OrientedLattice τ) (halg : IsAlgOverQJ L) :
    trdegQbar {L.g₂, L.g₃, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} =
        trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} ∧
      (5 : Cardinal) ≤ trdegQbar {jInvariant τ, nome τ, L.ω₁, L.ω₂, L.η₁, L.η₂} := by
  have h12 := (lemma_3_1_part3_legendre_proved τ hreg M).2.2.1
  have ⟨_, _, hgj, hj2⟩ := lemma_3_1_part3_general_weierstrass_proved τ hreg L halg
  exact ⟨hgj, by rwa [hj2, ← h12]⟩

end ModularSchanuel.Proofs
