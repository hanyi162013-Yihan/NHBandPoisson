module

public import PeriodicBands.RectangularVolumeCompensation
public import Mathlib.Analysis.Matrix.Order

/-! # The inverse row-Gram is bounded by every actual right inverse

This gives the inverse trace estimate without a separate inverse-diagonal
formula: the minimum-norm right inverse is compared by a positive Gram
matrix of the difference.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem right_inverse_row_gram_posDef (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (hAB : A * B = 1) :
    (A * A.conjTranspose).PosDef := by
  have hInj : Function.Injective A.vecMul := by
    intro x y hxy
    have h := congrArg (fun z => z ᵥ* B) hxy
    simpa only [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one] using h
  have h := (Matrix.PosDef.one : (1 : Matrix κ κ ℂ).PosDef).mul_mul_conjTranspose_same hInj
  simpa only [Matrix.mul_one] using h

theorem right_inverse_bounds_inverse_row_gram (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (hAB : A * B = 1) :
    (A * A.conjTranspose)⁻¹ ≤ B.conjTranspose * B := by
  let H := A * A.conjTranspose
  let R := H⁻¹
  let P := A.conjTranspose * R
  have hGram : H.PosDef := right_inverse_row_gram_posDef A B hAB
  have hRStar : R.conjTranspose = R := hGram.inv.isHermitian
  have hUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit
  have hRH : R * H = 1 := Matrix.nonsing_inv_mul H hUnit
  have hStarAB : B.conjTranspose * A.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hAB, Matrix.conjTranspose_one]
  have hCross₁ : B.conjTranspose * P = R := by
    change B.conjTranspose * (A.conjTranspose * R) = R
    rw [← Matrix.mul_assoc, hStarAB, one_mul]
  have hPStar : P.conjTranspose = R * A := by
    change (A.conjTranspose * R).conjTranspose = _
    rw [Matrix.conjTranspose_mul, hRStar, Matrix.conjTranspose_conjTranspose]
  have hCross₂ : P.conjTranspose * B = R := by rw [hPStar, Matrix.mul_assoc, hAB, mul_one]
  have hSelf : P.conjTranspose * P = R := by
    rw [hPStar]
    change (R * A) * (A.conjTranspose * R) = R
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← Matrix.mul_assoc R]
    change (R * H) * R = R
    rw [hRH, one_mul]
  have hDifference : (B - P).conjTranspose * (B - P) = B.conjTranspose * B - R := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hCross₁, hCross₂, hSelf]
    abel
  apply Matrix.le_iff.mpr
  change (B.conjTranspose * B - R).PosSemidef
  rw [← hDifference]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem rectangular_gram_trace_energy (B : Matrix κ ι ℂ) :
    (B.conjTranspose * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [← Complex.reCLM_apply, map_sum]
  simp only [map_sum, Complex.reCLM_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]

theorem right_inverse_inverse_gram_trace_bound (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (hAB : A * B = 1) :
    ((A * A.conjTranspose)⁻¹).trace.re ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  have hOrder := right_inverse_bounds_inverse_row_gram A B hAB
  have hPSD : (B.conjTranspose * B - (A * A.conjTranspose)⁻¹).PosSemidef := hOrder
  have h := (RCLike.nonneg_iff.mp hPSD.trace_nonneg).1
  simp only [Matrix.trace_sub, RCLike.re_eq_complex_re, Complex.sub_re, sub_nonneg,
    rectangular_gram_trace_energy] at h
  exact h

end PeriodicBands
