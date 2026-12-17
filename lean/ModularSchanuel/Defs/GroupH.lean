/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

/-!
# The Five-Dimensional Semidirect Group `H = GL₂ ⋉_det Gₐ` and Polynomial Space `A_d`

Concrete definitions of `H(F) = GL₂(F) ⋉_det F`, `GmGa(F) = Fˣ ⋉ F`, their
group laws, canonical projections `pr₁` and `pr₂`, action on `V_E ⊕ V_tor`,
unipotent Legendre generators `U₀, U₁`, and the unrestricted degree-`≤ d`
polynomial space `A_d`.
-/

namespace ModularSchanuel

/-- The five-dimensional algebraic group `H(F) = GL₂(F) ⋉_det F` over a field `F`. -/
@[ext]
structure GroupH (F : Type*) [Field F] where
  a : Matrix.GeneralLinearGroup (Fin 2) F
  b : F

/-- The two-dimensional affine group `(Gₘ ⋉ Gₐ)(F) = Fˣ ⋉ F` over a field `F`. -/
@[ext]
structure GroupGmGa (F : Type*) [Field F] where
  u : Fˣ
  b : F

namespace GroupH

variable {F : Type*} [Field F]

instance : One (GroupH F) where
  one := ⟨1, 0⟩

instance : Mul (GroupH F) where
  mul x y := ⟨x.a * y.a, x.b + x.a.det.val * y.b⟩

instance : Inv (GroupH F) where
  inv x := ⟨x.a⁻¹, -(x.a.det.val)⁻¹ * x.b⟩

@[simp] theorem one_a : (1 : GroupH F).a = 1 := rfl
@[simp] theorem one_b : (1 : GroupH F).b = 0 := rfl
@[simp] theorem mul_a (x y : GroupH F) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : GroupH F) : (x * y).b = x.b + x.a.det.val * y.b := rfl
@[simp] theorem inv_a (x : GroupH F) : (x⁻¹).a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : GroupH F) : (x⁻¹).b = -(x.a.det.val)⁻¹ * x.b := rfl

instance : Group (GroupH F) where
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp [map_mul]
      ring
  one_mul x := by
    ext
    · simp
    · simp
  mul_one x := by
    ext
    · simp
    · simp
  inv_mul_cancel x := by
    ext
    · simp
    · simp only [mul_b, inv_a, inv_b, one_b, map_inv, Units.val_inv_eq_inv_val]
      have hdet : x.a.det.val ≠ 0 := x.a.det.ne_zero
      field_simp [hdet]
      ring

end GroupH

namespace GroupGmGa

variable {F : Type*} [Field F]

instance : One (GroupGmGa F) where
  one := ⟨1, 0⟩

instance : Mul (GroupGmGa F) where
  mul x y := ⟨x.u * y.u, x.b + x.u.val * y.b⟩

instance : Inv (GroupGmGa F) where
  inv x := ⟨x.u⁻¹, -(x.u.val)⁻¹ * x.b⟩

@[simp] theorem one_u : (1 : GroupGmGa F).u = 1 := rfl
@[simp] theorem one_b : (1 : GroupGmGa F).b = 0 := rfl
@[simp] theorem mul_u (x y : GroupGmGa F) : (x * y).u = x.u * y.u := rfl
@[simp] theorem mul_b (x y : GroupGmGa F) : (x * y).b = x.b + x.u.val * y.b := rfl
@[simp] theorem inv_u (x : GroupGmGa F) : (x⁻¹).u = x.u⁻¹ := rfl
@[simp] theorem inv_b (x : GroupGmGa F) : (x⁻¹).b = -(x.u.val)⁻¹ * x.b := rfl

instance : Group (GroupGmGa F) where
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp
      ring
  one_mul x := by
    ext
    · simp
    · simp
  mul_one x := by
    ext
    · simp
    · simp
  inv_mul_cancel x := by
    ext
    · simp
    · simp only [mul_b, inv_u, inv_b, one_b, Units.val_inv_eq_inv_val]
      have hu : x.u.val ≠ 0 := x.u.ne_zero
      field_simp [hu]
      ring

end GroupGmGa

/-- The first projection `pr₁ : H(F) → GL₂(F)`, `(a, b) ↦ a`. -/
def pr1 (F : Type*) [Field F] : GroupH F →* Matrix.GeneralLinearGroup (Fin 2) F where
  toFun g := g.a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The second projection `pr₂ : H(F) → (Gₘ ⋉ Gₐ)(F)`, `(a, b) ↦ (det a, b)`. -/
def pr2 (F : Type*) [Field F] : GroupH F →* GroupGmGa F where
  toFun g := ⟨g.a.det, g.b⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_mul]

/-- The matrix action of `g = (a, b) ∈ H(F)` on the punctured-torus homology `V_tor ≅ F²`. -/
def torusMatrix {F : Type*} [Field F] (g : GroupH F) : Matrix (Fin 2) (Fin 2) F :=
  ![![g.a.det.val, g.b], ![0, 1]]

/-- The unrestricted space `A_d` of polynomials of total degree `≤ d` in 5 coordinates
`(a₁₁, a₁₂, a₂₁, a₂₂, b)` over a field `F`. -/
noncomputable abbrev PolySpaceAd (F : Type*) [Field F] (d : ℕ) :
    Submodule F (MvPolynomial (Fin 5) F) :=
  MvPolynomial.restrictTotalDegree (Fin 5) F d

/-- Evaluation of a 5-variable polynomial `P` at an element `g = (a, b) ∈ H(F)`. -/
noncomputable def evalAtH {F : Type*} [Field F] (g : GroupH F) (P : MvPolynomial (Fin 5) F) : F :=
  MvPolynomial.eval ![g.a.val 0 0, g.a.val 0 1, g.a.val 1 0, g.a.val 1 1, g.b] P

/-- Evaluation at `g ∈ H(F)` viewed as a dual covector on `PolySpaceAd F d`. -/
noncomputable def evalLinear (F : Type*) [Field F] (d : ℕ) (g : GroupH F) :
    Module.Dual F (PolySpaceAd F d) :=
  (MvPolynomial.aeval (R := F) ![g.a.val 0 0, g.a.val 0 1, g.a.val 1 0, g.a.val 1 1, g.b]).toLinearMap.comp
    (PolySpaceAd F d).subtype

/-- Left translation `(L_g P)(u) = P(g⁻¹ u)` on functions `H(F) → F`. -/
def leftTranslate {F : Type*} [Field F] (g : GroupH F) (P : GroupH F → F) : GroupH F → F :=
  fun u => P (g⁻¹ * u)

/-- Evaluation covector `e₀(P) = P(1_H)` at the identity of `H(F)`. -/
def evalAtOne {F : Type*} [Field F] (P : GroupH F → F) : F :=
  P 1

/-- Legendre `Γ(2)` unipotent generator `U₀ = [[1, 2], [0, 1]]`. -/
def legendreU0 (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) F :=
  ![![1, 2], ![0, 1]]

/-- Legendre `Γ(2)` unipotent generator `U₁ = [[1, 0], [-2, 1]]`. -/
def legendreU1 (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) F :=
  ![![1, 0], ![-2, 1]]

end ModularSchanuel
