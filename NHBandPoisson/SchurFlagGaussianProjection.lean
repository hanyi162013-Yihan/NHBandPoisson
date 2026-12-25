module

public import NHBandPoisson.ComplexKernelProjection
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Orthogonal regression for a full-rank row of the Schur constraint. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The minimum-norm lift of a row value under a surjective constraint. -/
def gaussianConstraintLift {K : Type*} [Fintype K]
    (C : Matrix I K ℂ) (s : I → ℂ) : K → ℂ :=
  Cᴴ *ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)

theorem gaussianConstraintLift_right_inverse {K : Type*} [Fintype K]
    (C : Matrix I K ℂ) (hC : (C * Cᴴ).det ≠ 0) (s : I → ℂ) :
    C *ᵥ gaussianConstraintLift C s = s := by
  rw [gaussianConstraintLift, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC), Matrix.one_mulVec]

theorem directionLengthSq_gaussianConstraintLift {K : Type*} [Fintype K]
    (C : Matrix I K ℂ) (hC : (C * Cᴴ).det ≠ 0) (s : I → ℂ) :
    directionLengthSq (gaussianConstraintLift C s) =
      (star s ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)).re := by
  let u := gaussianConstraintLift C s
  have h (x : K → ℂ) : directionLengthSq x = (star x ⬝ᵥ x).re := by
    change ∑ i, ‖x i‖ ^ 2 = Complex.reCLM (∑ i, star (x i) * x i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖x i‖ ^ 2 = (conj (x i) * x i).re
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h]
  change ((star u) ⬝ᵥ (Cᴴ *ᵥ ((C * Cᴴ)⁻¹ *ᵥ s))).re = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    show C *ᵥ u = s from gaussianConstraintLift_right_inverse C hC s]

theorem det_constraintPivotMatrix_gram_ne_zero
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) :
    let C := constraintPivotMatrix S (S * B)
    (C * Cᴴ).det ≠ 0 := by
  intro C
  rw [det_constraintGram_eq_pivot_sq_mul_kernelGram]
  exact mul_ne_zero
    (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hS))
    (det_constraintKernelGraph_gram_ne_zero B)

omit [DecidableEq I] [DecidableEq J] in
private theorem constraintPivotMatrix_mulVec
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (x : I ⊕ J → ℂ) :
    constraintPivotMatrix S (S * B) *ᵥ x =
      S *ᵥ ((x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr)) := by
  have h : constraintPivotMatrix S (S * B) = Matrix.fromCols S (S * B) := rfl
  rw [h, Matrix.fromCols_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]

theorem exists_constraintKernelGraph_mulVec_of_constraint_zero
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (x : I ⊕ J → ℂ)
    (hx : constraintPivotMatrix S (S * B) *ᵥ x = 0) :
    ∃ z : J → ℂ, constraintKernelGraph B *ᵥ z = x := by
  rw [constraintPivotMatrix_mulVec] at hx
  have he : (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr) = 0 :=
    (Matrix.mulVec_injective_of_det_ne_zero hS) (hx.trans (Matrix.mulVec_zero _).symm)
  have hl : -(B *ᵥ (x ∘ Sum.inr)) = x ∘ Sum.inl :=
    (eq_neg_of_add_eq_zero_left he).symm
  have hG : constraintKernelGraph B = Matrix.fromRows (-B) 1 := by
    ext (i | i) j <;> rfl
  refine ⟨x ∘ Sum.inr, ?_⟩
  rw [hG, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, hl]
  funext i
  cases i <;> rfl

/-- In the original Gaussian coordinates the graph projector is the
identity minus the regression on the constrained row value. -/
theorem kernelCoordinateProjection_constraintKernelGraph
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (x : I ⊕ J → ℂ) :
    let C := constraintPivotMatrix S (S * B)
    let G := constraintKernelGraph B
    kernelCoordinateProjection G *ᵥ x = x - gaussianConstraintLift C (C *ᵥ x) := by
  intro C G
  let u := gaussianConstraintLift C (C *ᵥ x)
  have hC : (C * Cᴴ).det ≠ 0 := det_constraintPivotMatrix_gram_ne_zero S B hS
  have hCu : C *ᵥ u = C *ᵥ x := gaussianConstraintLift_right_inverse C hC _
  have hCG : C * G = 0 := constraintKernelGraph_mul_eq_zero S B
  have hGu : Gᴴ *ᵥ u = 0 := by
    have h : Gᴴ * Cᴴ = 0 := by
      rw [← Matrix.conjTranspose_mul,hCG,Matrix.conjTranspose_zero]
    dsimp only [u, gaussianConstraintLift]
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  apply kernelCoordinateProjection_mulVec_eq_of_constraints G (det_constraintKernelGraph_gram_ne_zero B)
  · apply exists_constraintKernelGraph_mulVec_of_constraint_zero S B hS
    rw [Matrix.mulVec_sub, hCu, sub_self]
  · simpa only [sub_sub_cancel] using hGu

end NHBandPoisson
