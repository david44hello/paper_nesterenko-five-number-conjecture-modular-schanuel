/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import ModularSchanuel.Defs.Transcendence

@[expose] public section

/-!
# Modular Invariants, Legendre Normalization, and Oriented Elliptic Lattices

Defines `θ = 2πi`, the nome `q = exp(2πiτ)`, the modular `j`-invariant and its
ordinary `τ`-derivatives and logarithmic `q`-derivatives on Mathlib's actual
`E2`, `E₄`, `E₆`, the Legendre Weierstrass invariants `g₂(λ)`, `g₃(λ)`, `Δ(λ)`,
and the structure of an oriented elliptic lattice with Legendre normalization.
-/

namespace ModularSchanuel

/-- The period constant `θ = 2πi`. -/
noncomputable def theta : ℂ :=
  2 * Real.pi * Complex.I

/-- The nome `q = e^{2πiτ}` for `τ ∈ ℍ`. -/
noncomputable def nome (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (theta * (τ : ℂ))

/-- The modular invariant `j(τ) = 1728 E₄(τ)³ / (E₄(τ)³ - E₆(τ)²)`. -/
noncomputable def jInvariant (τ : UpperHalfPlane) : ℂ :=
  1728 * ModularForm.E₄ τ ^ 3 / (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2)

/-- The ordinary first `τ`-derivative `j'(τ) = d/dτ j(τ)`. -/
noncomputable def jDeriv (τ : UpperHalfPlane) : ℂ :=
  deriv (jInvariant ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

/-- The ordinary second `τ`-derivative `j''(τ) = d²/dτ² j(τ)`. -/
noncomputable def jDeriv2 (τ : UpperHalfPlane) : ℂ :=
  deriv (deriv (jInvariant ∘ UpperHalfPlane.ofComplex)) (τ : ℂ)

/-- The logarithmic `q`-derivative `Dj(τ) = θ⁻¹ d/dτ j(τ)`. -/
noncomputable def jLogDeriv (τ : UpperHalfPlane) : ℂ :=
  Derivative.normalizedDerivOfComplex jInvariant τ

/-- The second logarithmic `q`-derivative `D²j(τ) = D(Dj)(τ)`. -/
noncomputable def jLogDeriv2 (τ : UpperHalfPlane) : ℂ :=
  Derivative.normalizedDerivOfComplex (Derivative.normalizedDerivOfComplex jInvariant) τ

/-- Legendre `j`-invariant formula `256 (λ² - λ + 1)³ / (λ² (1 - λ)²)`. -/
noncomputable def legendreJ (lam : ℂ) : ℂ :=
  256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)

/-- Short Weierstrass invariant `g₂(λ) = (4/3)(λ² - λ + 1)` of the Legendre curve. -/
noncomputable def legendreG2 (lam : ℂ) : ℂ :=
  (4 / 3 : ℂ) * (lam ^ 2 - lam + 1)

/-- Short Weierstrass invariant `g₃(λ) = (4/27)(2λ - 1)(λ + 1)(λ - 2)` of the Legendre curve. -/
noncomputable def legendreG3 (lam : ℂ) : ℂ :=
  (4 / 27 : ℂ) * (2 * lam - 1) * (lam + 1) * (lam - 2)

/-- Short Weierstrass discriminant `Δ(λ) = g₂(λ)³ - 27 g₃(λ)²`. -/
noncomputable def legendreDelta (lam : ℂ) : ℂ :=
  legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2

/-- Short Weierstrass `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)`. -/
noncomputable def weierstrassJ (g₂ g₃ : ℂ) : ℂ :=
  1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2)

/-- An oriented complex elliptic lattice `Λ = ℤω₁ + ℤω₂` with period ratio `ω₂/ω₁ = τ ∈ ℍ`,
Weierstrass invariants `(g₂, g₃)`, and quasi-periods `(η₁, η₂)` obeying Legendre's relation
and the standard homogeneous Fourier relations with `(E₂(τ), E₄(τ), E₆(τ))`. -/
structure OrientedLattice (τ : UpperHalfPlane) where
  ω₁ : ℂ
  ω₂ : ℂ
  η₁ : ℂ
  η₂ : ℂ
  g₂ : ℂ
  g₃ : ℂ
  ω₁_ne_zero : ω₁ ≠ 0
  ratio_eq : ω₂ / ω₁ = (τ : ℂ)
  legendre_rel : η₁ * ω₂ - η₂ * ω₁ = theta
  g₂_homog : g₂ = ω₁⁻¹ ^ 4 * ((1 / 12 : ℂ) * theta ^ 4 * ModularForm.E₄ τ)
  g₃_homog : g₃ = ω₁⁻¹ ^ 6 * (-(1 / 216 : ℂ) * theta ^ 6 * ModularForm.E₆ τ)
  η₁_homog : η₁ = ω₁⁻¹ * (-(1 / 12 : ℂ) * theta ^ 2 * EisensteinSeries.E2 τ)

/-- The Betti-to-de Rham period matrix `P_E = [[ω₁, ω₂], [-η₁, -η₂]]`. -/
def periodMatrix {τ : UpperHalfPlane} (L : OrientedLattice τ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![L.ω₁, L.ω₂], ![-L.η₁, -L.η₂]]

/-- A Legendre Weierstrass model `E_λ : y² = 4x³ - g₂(λ)x - g₃(λ)` with `j(E_λ) = j(τ)`. -/
structure LegendreModel (τ : UpperHalfPlane) extends OrientedLattice τ where
  lam : ℂ
  lam_ne_zero : lam ≠ 0
  lam_ne_one : lam ≠ 1
  j_eq : legendreJ lam = jInvariant τ
  g₂_legendre : g₂ = legendreG2 lam
  g₃_legendre : g₃ = legendreG3 lam

/-- The short Weierstrass invariants `g₂, g₃` are algebraic over `ℚ(j(τ))`. -/
def IsAlgOverQJ {τ : UpperHalfPlane} (L : OrientedLattice τ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin ℚ ({jInvariant τ} : Set ℂ)) L.g₂ ∧
  IsAlgebraic (IntermediateField.adjoin ℚ ({jInvariant τ} : Set ℂ)) L.g₃

/-- The short Weierstrass curve `E` is defined over `ℚ̄` (`g₂, g₃ ∈ ℚ̄`). -/
def IsOverQbar {τ : UpperHalfPlane} (L : OrientedLattice τ) : Prop :=
  L.g₂ ∈ Qbar ∧ L.g₃ ∈ Qbar

/-- The arbitrary-lattice period field `L_Λ = ℚ̄(τ, q, j(τ), ω₁, ω₂, η₁, η₂)`. -/
noncomputable def latticeField {τ : UpperHalfPlane} (L : OrientedLattice τ) : Set ℂ :=
  {(τ : ℂ), nome τ, jInvariant τ, L.ω₁, L.ω₂, L.η₁, L.η₂}

/-- The three comparison generator sets `F₁, F₂, F₃` from Lemma 3.1(3). -/
def gensF1 {τ : UpperHalfPlane} (M : LegendreModel τ) : Set ℂ :=
  {M.lam, nome τ, M.ω₁, M.ω₂, M.η₁, M.η₂}

/-- The Eisenstein generator set `{q, τ, π, E₂(τ), E₄(τ), E₆(τ)}`. -/
noncomputable def gensF2 (τ : UpperHalfPlane) : Set ℂ :=
  {nome τ, (τ : ℂ), (Real.pi : ℂ), EisensteinSeries.E2 τ, ModularForm.E₄ τ, ModularForm.E₆ τ}

/-- The modular-derivative generator set `{q, τ, π, j(τ), j'(τ), j''(τ)}`. -/
noncomputable def gensF3 (τ : UpperHalfPlane) : Set ℂ :=
  {nome τ, (τ : ℂ), (Real.pi : ℂ), jInvariant τ, jDeriv τ, jDeriv2 τ}

end ModularSchanuel
