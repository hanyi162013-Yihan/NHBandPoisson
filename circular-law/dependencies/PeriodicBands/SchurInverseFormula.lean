module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Complex.Basic

/-! # The actual Schur inverse used in Appendix C.10

The hypotheses concern the original prefix and its actual Schur pivot.
The conclusion gives invertibility of the enlarged prefix and formula
(C.30) for the nonsingular matrix inverse.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem schur_prefix_isUnit (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B)) :
    IsUnit (Matrix.fromBlocks A B C D) := by
  letI := hA.invertible
  apply Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr
  simpa only [Matrix.invOf_eq_nonsing_inv] using hP

theorem schur_actual_inverse (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B)) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
        (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
        ((D - C * A⁻¹ * B)⁻¹) := by
  letI := hA.invertible
  have hPivot : IsUnit (D - C * ⅟A * B) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hP
  letI := hPivot.invertible
  letI := (schur_prefix_isUnit A B C D hA hP).invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₁₁_eq A B C D

end PeriodicBands
