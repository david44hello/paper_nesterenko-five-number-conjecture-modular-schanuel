/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-!
# Transcendence Degree over Qbar and Non-CM Points

Core definitions for the algebraic closure of `ℚ` inside `ℂ`, transcendence degree
over `ℚ̄`, algebraic closures of intermediate subfields in `ℂ`, and complex
multiplication (CM) vs. non-CM points in the upper half-plane `ℍ`.
-/

namespace ModularSchanuel

/-- The algebraic closure `ℚ̄` of `ℚ` inside `ℂ`. -/
noncomputable abbrev Qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

/-- The subfield `ℚ̄(S) ⊆ ℂ` generated over `ℚ̄` by a set `S : Set ℂ`. -/
noncomputable abbrev QbarAdjoin (S : Set ℂ) : IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar S

/-- The transcendence degree `trdeg_{ℚ̄} ℚ̄(S)` as a cardinal. -/
noncomputable abbrev trdegQbar (S : Set ℂ) : Cardinal :=
  Algebra.trdeg Qbar (QbarAdjoin S)

/-- The algebraic closure inside `ℂ` of an intermediate field `L` over `ℚ̄`. -/
noncomputable abbrev algClosureInC (L : IntermediateField Qbar ℂ) : Subfield ℂ :=
  (algebraicClosure L ℂ).toSubfield

/-- Algebraic independence of a family of complex numbers over `ℚ̄`. -/
abbrev AlgIndepQbar {ι : Type*} (v : ι → ℂ) : Prop :=
  AlgebraicIndependent Qbar v

/-- A point `τ ∈ ℍ` has complex multiplication (CM) iff it is imaginary quadratic,
i.e., satisfies `A + B τ + C τ² = 0` for integers `A, B, C` with `A > 0` and `C > 0`. -/
def IsCM (τ : UpperHalfPlane) : Prop :=
  ∃ A B C : ℤ, 0 < A ∧ 0 < C ∧
    (A : ℂ) + (B : ℂ) * (τ : ℂ) + (C : ℂ) * (τ : ℂ) ^ 2 = 0

/-- A point `τ ∈ ℍ` is non-CM iff it is not imaginary quadratic. -/
def IsNonCM (τ : UpperHalfPlane) : Prop :=
  ¬ IsCM τ

end ModularSchanuel
