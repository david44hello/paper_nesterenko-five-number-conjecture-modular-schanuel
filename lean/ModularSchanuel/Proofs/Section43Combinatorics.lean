/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ModularSchanuel.Defs.GroupH

@[expose] public section

/-!
# Section 4.3 Combinatorics: Step 1 Exponents, Step 3 Packet Bounds, and Step 4 Contradiction

Unconditional pure-Mathlib proofs of:
- Step 1 exponent and integer parameter choice (`C13`),
- Step 3(3) packet-degree and dyadic-exponent inequalities (`C15`),
- Step 4 hockey-stick identity (`C14a`), jet monotonicity (`C14b`), factorwise `L₀⁵`
  ratio bound (`C14c`), rank-nullity jet-kernel codimension (`C14d`), and complete
  mean-jet-order contradiction on actual linear jet maps (`C14e`).
-/

namespace ModularSchanuel.Proofs

/-- Step 1: Existence of valid exponents `(α, β₋, β₊)` and positive integers `(L₀, d)`
satisfying `L₀ d - L₀⁵ > ((3 - η₀) / η₀) d`. -/
theorem sec4_3_step1_exponents_proved (γ α₀ η₀ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (_hα0 : 0 < α₀) (hα1 : α₀ < 1) (hη0 : 0 < η₀) (hη1 : η₀ < 1) :
    (∃ α β_minus β_plus : ℝ,
      α₀ < α ∧ α < 1 ∧
      max γ (max (7 / 10 : ℝ) ((1 + α) / 2)) < β_minus ∧
      β_minus < β_plus ∧ β_plus < 1) ∧
    (∃ L₀ d : ℕ, 1 ≤ L₀ ∧ 1 ≤ d ∧
      (3 - η₀) / η₀ < (L₀ : ℝ) ∧
      (L₀ : ℝ) ^ 5 / ((L₀ : ℝ) - (3 - η₀) / η₀) < (d : ℝ) ∧
      ((3 - η₀) / η₀) * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5) := by
  constructor
  · let α : ℝ := (α₀ + 1) / 2
    have hα_gt : α₀ < α := by dsimp [α]; linarith
    have hα_lt : α < 1 := by dsimp [α]; linarith
    let M : ℝ := max γ (max (7 / 10 : ℝ) ((1 + α) / 2))
    have hM_lt : M < 1 := by
      dsimp [M]
      refine max_lt hγ1 (max_lt (by norm_num) ?_)
      linarith
    refine ⟨α, (M + 1) / 2, (M + 3) / 4, hα_gt, hα_lt, ?_, ?_, ?_⟩
    · change M < (M + 1) / 2; linarith
    · linarith
    · linarith
  · let C₀ : ℝ := (3 - η₀) / η₀
    have hC₀_pos : 0 < C₀ := div_pos (by linarith) hη0
    let L₀ : ℕ := Nat.floor C₀ + 1
    have hL₀_ge : 1 ≤ L₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hC₀_lt : C₀ < (L₀ : ℝ) := by
      dsimp [L₀]
      push_cast
      exact Nat.lt_floor_add_one C₀
    have hδ_pos : 0 < (L₀ : ℝ) - C₀ := sub_pos.mpr hC₀_lt
    let rhs : ℝ := (L₀ : ℝ) ^ 5 / ((L₀ : ℝ) - C₀)
    let d : ℕ := Nat.floor rhs + 1
    have hd_ge : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
    have hd_gt : rhs < (d : ℝ) := by
      dsimp [d]
      push_cast
      exact Nat.lt_floor_add_one rhs
    have hgap : C₀ * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5 := by
      have h1 : (L₀ : ℝ) ^ 5 < ((L₀ : ℝ) - C₀) * (d : ℝ) := by
        have := (div_lt_iff₀ hδ_pos).mp hd_gt
        linarith
      linarith
    exact ⟨L₀, d, hL₀_ge, hd_ge, hC₀_lt, hd_gt, hgap⟩

/-- Step 3(3): Packet-degree and dyadic-exponent inequalities for `m = ⌊ε log₂ k⌋`. -/
theorem sec4_3_step3_packet_exponents_proved (ε : ℝ) (hε : 0 < ε) (r : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    let m : ℕ := Nat.floor (ε * Real.log (k : ℝ) / Real.log 2)
    ((2 : ℝ) ^ m ≤ (k : ℝ) ^ ε) ∧
      ((1 / 2 : ℝ) * (k : ℝ) ^ ε < (2 : ℝ) ^ m) ∧
      ((2 : ℝ) ^ (m * r ^ 2) ≤ (k : ℝ) ^ (ε * (r : ℝ) ^ 2)) := by
  intro m
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_nonneg : (0 : ℝ) ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
  have hx_nonneg : (0 : ℝ) ≤ ε * Real.log (k : ℝ) / Real.log 2 :=
    div_nonneg (mul_nonneg hε.le hlogk_nonneg) hlog2_pos.le
  have hm_le : (m : ℝ) ≤ ε * Real.log (k : ℝ) / Real.log 2 := Nat.floor_le hx_nonneg
  have hm_gt : ε * Real.log (k : ℝ) / Real.log 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2m_eq : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) m, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hkε_eq : (k : ℝ) ^ ε = Real.exp (ε * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hk_pos]
    ring_nf
  have h1 : (2 : ℝ) ^ m ≤ (k : ℝ) ^ ε := by
    rw [h2m_eq, hkε_eq]
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hlog2_pos).mp hm_le
  have h2 : (1 / 2 : ℝ) * (k : ℝ) ^ ε < (2 : ℝ) ^ m := by
    have hmul : (k : ℝ) ^ ε < (2 : ℝ) ^ (m + 1) := by
      have h2m1_eq : (2 : ℝ) ^ (m + 1) = Real.exp (((m : ℝ) + 1) * Real.log 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (m + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        ring_nf
      rw [hkε_eq, h2m1_eq]
      apply Real.exp_lt_exp.mpr
      exact (div_lt_iff₀ hlog2_pos).mp hm_gt
    rw [pow_succ] at hmul
    linarith
  have h3 : (2 : ℝ) ^ (m * r ^ 2) ≤ (k : ℝ) ^ (ε * (r : ℝ) ^ 2) := by
    have hpow : ((2 : ℝ) ^ m) ^ (r ^ 2) ≤ ((k : ℝ) ^ ε) ^ (r ^ 2) :=
      pow_le_pow_left₀ (by positivity) h1 (r ^ 2)
    rw [← pow_mul] at hpow
    have hrhs : ((k : ℝ) ^ ε) ^ (r ^ 2) = (k : ℝ) ^ (ε * (r : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ ε) (r ^ 2), ← Real.rpow_mul hk_pos.le]
      push_cast
      rfl
    simpa [hrhs] using hpow
  exact ⟨h1, h2, h3⟩

/-- Step 4: Exact hockey-stick identity `∑_{j=1}^{n₀} choose(j + 3, 4) = choose(n₀ + 4, 5)`. -/
theorem sec4_3_step4_hockey_stick_proved (n₀ : ℕ) :
    ∑ j ∈ Finset.Icc 1 n₀, Nat.choose (j + 3) 4 = Nat.choose (n₀ + 4) 5 := by
  induction n₀ with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    have h : n + 1 + 3 = n + 4 := by omega
    have h2 : n + 1 + 4 = (n + 4) + 1 := by omega
    rw [h, h2, Nat.choose_succ_succ (n + 4) 4, add_comm]

/-- Step 4: Jet-codimension monotonicity `choose(j - 1 + d_W, d_W) ≤ choose(j + 3, 4)`
for `d_W ≤ 4` and `1 ≤ j`. -/
theorem sec4_3_step4_dim_mono_proved (d_W j : ℕ) (hdW : d_W ≤ 4) (hj : 1 ≤ j) :
    Nat.choose (j - 1 + d_W) d_W ≤ Nat.choose (j + 3) 4 := by
  have h1 : j + 3 = (j - 1) + 4 := by omega
  rw [h1, ← Nat.choose_symm_add (a := j - 1) (b := d_W), ← Nat.choose_symm_add (a := j - 1) (b := 4)]
  exact Nat.choose_le_choose (j - 1) (by omega)

/-- Helper: 5-factor descending factorial formula for `n + 4`. -/
private lemma descFactorial_five (n : ℕ) :
    (n + 4).descFactorial 5 = (n + 4) * (n + 3) * (n + 2) * (n + 1) * n := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : n + 4 - 1 = n + 3 := by omega
  have h2 : n + 4 - 2 = n + 2 := by omega
  have h3 : n + 4 - 3 = n + 1 := by omega
  have h4 : n + 4 - 4 = n := by omega
  rw [h1, h2, h3, h4]
  ring

/-- Step 4: Exact factorwise ratio bound
`choose(L₀ d + 4, 5) ≤ L₀⁵ choose(d + 5, 5)` and real ratio `≤ L₀⁵`. -/
theorem sec4_3_step4_factor_bound_proved (L₀ d : ℕ) (hL : 1 ≤ L₀) (hd : 1 ≤ d) :
    Nat.choose (L₀ * d + 4) 5 ≤ L₀ ^ 5 * Nat.choose (d + 5) 5 ∧
      (Nat.choose (L₀ * d + 4) 5 : ℝ) / (Nat.choose (d + 5) 5 : ℝ) ≤ (L₀ : ℝ) ^ 5 := by
  have hnat : Nat.choose (L₀ * d + 4) 5 ≤ L₀ ^ 5 * Nat.choose (d + 5) 5 := by
    have hfac : 0 < Nat.factorial 5 := Nat.factorial_pos 5
    refine Nat.le_of_mul_le_mul_left ?_ hfac
    have hL_eq : Nat.factorial 5 * Nat.choose (L₀ * d + 4) 5 =
        (L₀ * d + 4).descFactorial 5 := (Nat.descFactorial_eq_factorial_mul_choose _ 5).symm
    have hR_eq : Nat.factorial 5 * (L₀ ^ 5 * Nat.choose (d + 5) 5) =
        L₀ ^ 5 * (d + 5).descFactorial 5 := by
      rw [← mul_assoc, mul_comm (Nat.factorial 5) (L₀ ^ 5), mul_assoc,
        ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [hL_eq, hR_eq, descFactorial_five (L₀ * d)]
    have h5 : d + 5 = (d + 1) + 4 := by omega
    rw [h5, descFactorial_five (d + 1)]
    have f4 : L₀ * d + 4 ≤ L₀ * ((d + 1) + 4) := by nlinarith
    have f3 : L₀ * d + 3 ≤ L₀ * ((d + 1) + 3) := by nlinarith
    have f2 : L₀ * d + 2 ≤ L₀ * ((d + 1) + 2) := by nlinarith
    have f1 : L₀ * d + 1 ≤ L₀ * ((d + 1) + 1) := by nlinarith
    have f0 : L₀ * d ≤ L₀ * (d + 1) := by nlinarith
    have hprod :
        (L₀ * d + 4) * (L₀ * d + 3) * (L₀ * d + 2) * (L₀ * d + 1) * (L₀ * d) ≤
          (L₀ * ((d + 1) + 4)) * (L₀ * ((d + 1) + 3)) * (L₀ * ((d + 1) + 2)) *
            (L₀ * ((d + 1) + 1)) * (L₀ * (d + 1)) := by
      gcongr
    calc
      (L₀ * d + 4) * (L₀ * d + 3) * (L₀ * d + 2) * (L₀ * d + 1) * (L₀ * d)
          ≤ (L₀ * ((d + 1) + 4)) * (L₀ * ((d + 1) + 3)) * (L₀ * ((d + 1) + 2)) *
              (L₀ * ((d + 1) + 1)) * (L₀ * (d + 1)) := hprod
      _ = L₀ ^ 5 * (((d + 1) + 4) * ((d + 1) + 3) * ((d + 1) + 2) * ((d + 1) + 1) * (d + 1)) := by
          ring
  refine ⟨hnat, ?_⟩
  have hNd_pos : (0 : ℝ) < (Nat.choose (d + 5) 5 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 5 ≤ d + 5)
  rw [div_le_iff₀ hNd_pos]
  exact_mod_cast hnat

/-- Step 4 (rank-nullity jet codimension): For any `F`-linear jet map `J : A_d →ₗ W`
into a finite-dimensional space with `finrank W ≤ choose(j - 1 + d_W, d_W)`,
`choose(d + 5, 5) ≤ finrank (ker J) + choose(j - 1 + d_W, d_W)`.
Parametrized by `hfin : finrank F (PolySpaceAd F d) = choose (d + 5) 5`. -/
theorem sec4_3_step4_jet_kernel_codim_of {F : Type*} [Field F] {W : Type*}
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    (d d_W j : ℕ) (hfin : Module.finrank F (PolySpaceAd F d) = Nat.choose (d + 5) 5)
    (J : PolySpaceAd F d →ₗ[F] W)
    (hW : Module.finrank F W ≤ Nat.choose (j - 1 + d_W) d_W) :
    Nat.choose (d + 5) 5 ≤ Module.finrank F (LinearMap.ker J) + Nat.choose (j - 1 + d_W) d_W := by
  have hrn : Module.finrank F (LinearMap.range J) + Module.finrank F (LinearMap.ker J) =
      Module.finrank F (PolySpaceAd F d) := LinearMap.finrank_range_add_finrank_ker J
  have hrng : Module.finrank F (LinearMap.range J) ≤ Module.finrank F W :=
    Submodule.finrank_le (LinearMap.range J)
  omega

/-- Step 4: Mean-jet-order contradiction under `d_W ≤ 4` for actual linear jet maps
`J k j : A_d →ₗ W j` with separate jet-dimension and mean-order upper-bound hypotheses.
Parametrized by `hfin : finrank F (PolySpaceAd F d) = choose (d + 5) 5`. -/
theorem sec4_3_step4_mean_order_contradiction_of {F : Type*} [Field F]
    {W : ℕ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)]
    [∀ j, Module.Finite F (W j)]
    (η₀ : ℝ) (_hη0 : 0 < η₀) (_hη1 : η₀ < 1)
    (d_W L₀ d : ℕ) (hdW : d_W ≤ 4) (hL : 1 ≤ L₀) (hd : 1 ≤ d)
    (hfin : Module.finrank F (PolySpaceAd F d) = Nat.choose (d + 5) 5)
    (hgap : ((3 - η₀) / η₀) * (d : ℝ) < (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5)
    (J : ℕ → (j : ℕ) → PolySpaceAd F d →ₗ[F] W j)
    (hW : ∀ j, 1 ≤ j → j ≤ L₀ * d → Module.finrank F (W j) ≤ Nat.choose (j - 1 + d_W) d_W) :
    ¬ (∀ ε > 0, ∀ᶠ k in Filter.atTop,
        ((∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j)) : ℕ) : ℝ) /
            (Nat.choose (d + 5) 5 : ℝ) ≤
          ((3 - η₀) / η₀) * (d : ℝ) + ε) := by
  intro hup
  let ε : ℝ := ((L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5 - ((3 - η₀) / η₀) * (d : ℝ)) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨k, hk⟩ := (hup ε hε_pos).exists
  have hsum_nat :
      (L₀ * d) * Nat.choose (d + 5) 5 ≤
        (∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j))) +
          Nat.choose (L₀ * d + 4) 5 := by
    calc
      (L₀ * d) * Nat.choose (d + 5) 5
          = ∑ _j ∈ Finset.Icc 1 (L₀ * d), Nat.choose (d + 5) 5 := by
            simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ ∑ j ∈ Finset.Icc 1 (L₀ * d),
            (Module.finrank F (LinearMap.ker (J k j)) + Nat.choose (j + 3) 4) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            have hcod := sec4_3_step4_jet_kernel_codim_of d d_W j hfin (J k j) (hW j hj.1 hj.2)
            exact hcod.trans
              (Nat.add_le_add_left (sec4_3_step4_dim_mono_proved d_W j hdW hj.1) _)
      _ = (∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j))) +
            ∑ j ∈ Finset.Icc 1 (L₀ * d), Nat.choose (j + 3) 4 := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j))) +
            Nat.choose (L₀ * d + 4) 5 := by
            rw [sec4_3_step4_hockey_stick_proved]
  have hNd_pos : (0 : ℝ) < (Nat.choose (d + 5) 5 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 5 ≤ d + 5)
  have hsum_real :
      ((L₀ : ℝ) * (d : ℝ)) * (Nat.choose (d + 5) 5 : ℝ) ≤
        ((∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j)) : ℕ) : ℝ) +
          (Nat.choose (L₀ * d + 4) 5 : ℝ) := by
    exact_mod_cast hsum_nat
  have hlow_div :
      (L₀ : ℝ) * (d : ℝ) -
          (Nat.choose (L₀ * d + 4) 5 : ℝ) / (Nat.choose (d + 5) 5 : ℝ) ≤
        ((∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j)) : ℕ) : ℝ) /
          (Nat.choose (d + 5) 5 : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNd_pos]
    linarith
  have hratio :
      (Nat.choose (L₀ * d + 4) 5 : ℝ) / (Nat.choose (d + 5) 5 : ℝ) ≤ (L₀ : ℝ) ^ 5 :=
    (sec4_3_step4_factor_bound_proved L₀ d hL hd).2
  have hlow :
      (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5 ≤
        ((∑ j ∈ Finset.Icc 1 (L₀ * d), Module.finrank F (LinearMap.ker (J k j)) : ℕ) : ℝ) /
          (Nat.choose (d + 5) 5 : ℝ) := by
    linarith
  have hcontra : (L₀ : ℝ) * (d : ℝ) - (L₀ : ℝ) ^ 5 ≤ ((3 - η₀) / η₀) * (d : ℝ) + ε :=
    hlow.trans hk
  dsimp [ε] at hcontra
  linarith

end ModularSchanuel.Proofs
