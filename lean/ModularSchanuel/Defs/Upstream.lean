/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import ModularSchanuel.Defs.Modular

@[expose] public section

/-!
# Explicit Classical External Mathematical Premises (A2/A4 Separation)

Every classical theorem imported by the pure-Mathlib conditional reductions in
`Paper/Statements.lean` enters here as an explicit, source-faithful hypothesis
structure (zero custom kernel declarations). None of the paper's own §4
deductions or unrefereed upstream `[OAI-Mon26, OAI-Sch26]` geometric bridges
are packaged here; those unformalized layers are documented explicitly in
`CLAIM_MAP.tsv` and `AUDIT_NOTES.md`.

External classical refereed sources:
- `[Gel34, p. 628]` / `[Sch35]` (Refereed, 1934/1935): Gel'fond–Schneider theorem.
- `[Chu76]` / Chudnovsky ICM 1978, p. 343 Cor. 2 (Refereed): CM period algebraic
  independence `trdeg_ℚ ℚ(π, ω₁) = 2` for a CM elliptic curve over `ℚ̄`.
- `[BW25, eq. (3.5)]` (Refereed, Hardy–Ramanujan J. 48 (2025), Part A, 10–29):
  classical CM quasi-period relation for a primitive quadratic equation and a
  Weierstrass model over `ℚ̄`.
-/

namespace ModularSchanuel

/-- Classical modular-form valence-formula consequence: for a non-CM point `τ ∈ ℍ`,
`τ` is not `SL₂(ℤ)`-equivalent to `i` or `e^{2πi/3}`, hence `E₄(τ) ≠ 0` and `E₆(τ) ≠ 0`
(equivalently `j(τ) ∉ {0, 1728}`). -/
structure NonCMRegularity (τ : UpperHalfPlane) : Prop where
  E₄_ne_zero : ModularForm.E₄ τ ≠ 0
  E₆_ne_zero : ModularForm.E₆ τ ≠ 0

/-- Source-level Gel'fond–Schneider theorem (`[Gel34, p. 628]`, `[Sch35]`, refereed):
if `α ∈ ℚ̄ \ {0, 1}`, `β ∈ ℚ̄ \ ℚ`, and `exp w = α`, then `exp (β w) ∉ ℚ̄`. -/
structure GelfondSchneiderHyp : Prop where
  exp_mul_not_mem_Qbar :
    ∀ (α β w : ℂ),
      α ∈ Qbar → α ≠ 0 → α ≠ 1 →
      β ∈ Qbar → (∀ r : ℚ, (r : ℂ) ≠ β) →
      Complex.exp w = α →
      Complex.exp (β * w) ∉ Qbar

/-- Classical CM algebraic model existence: every CM point `τ ∈ ℍ` admits a short
Weierstrass model `E/ℚ̄` (`g₂, g₃ ∈ ℚ̄`) with period ratio `ω₂/ω₁ = τ`. -/
structure ExistsQbarModelOfCM : Prop where
  exists_model : ∀ τ : UpperHalfPlane, IsCM τ → ∃ L : OrientedLattice τ, IsOverQbar L

/-- Source-level CM quasi-period relation (`[BW25, eq. (3.5)]`, refereed): for any CM
point `τ ∈ ℍ` solving a primitive quadratic equation `A + B τ + C τ² = 0` (`A, C > 0`,
`gcd(A, |B|, C) = 1`) and any `ℚ̄`-model `L : OrientedLattice τ`, there exists `κ ∈ ℚ̄`
with `A η₁ - C τ η₂ - κ ω₂ = 0`. -/
structure BW25CMQuasiPeriodHyp : Prop where
  cm_quasi_period_rel :
    ∀ (τ : UpperHalfPlane) (A B C : ℤ),
      0 < A → 0 < C →
      Int.gcd A (Int.gcd B.natAbs C.natAbs) = 1 →
      (A : ℂ) + (B : ℂ) * (τ : ℂ) + (C : ℂ) * (τ : ℂ) ^ 2 = 0 →
      ∀ (L : OrientedLattice τ), IsOverQbar L →
        ∃ κ : ℂ, κ ∈ Qbar ∧
          (A : ℂ) * L.η₁ - (C : ℂ) * (τ : ℂ) * L.η₂ - κ * L.ω₂ = 0

/-- Source-level Chudnovsky CM period theorem (`[Chu76]`; Chudnovsky ICM 1978,
p. 343 Cor. 2, refereed): for any CM point `τ ∈ ℍ` and any `ℚ̄`-model
`L : OrientedLattice τ`, `trdeg_ℚ ℚ(π, ω₁) = 2`. -/
structure ChudnovskyPeriodHyp : Prop where
  trdeg_pi_omega1 :
    ∀ (τ : UpperHalfPlane), IsCM τ →
      ∀ (L : OrientedLattice τ), IsOverQbar L →
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({(Real.pi : ℂ), L.ω₁} : Set ℂ)) = 2

end ModularSchanuel
