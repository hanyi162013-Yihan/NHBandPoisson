module

public import PeriodicBands.SelectorCrossMatrix

/-! # Euclidean contraction and affine energy identities for a real matrix -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem real_matrix_norm_le_one_of_gram_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hCap : (1 - A.transpose * A).PosSemidef) : ‖A‖ ≤ 1 := by
  have hGram : (A.transpose * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  have hNorm := real_positive_contraction_norm_le_one (A.transpose * A) hGram hCap
  have hEq : ‖A.transpose * A‖ = ‖A‖ * ‖A‖ := by
    simpa using Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hEq] at hNorm
  nlinarith [norm_nonneg A]

theorem real_transpose_image_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hCap : (1 - A.transpose * A).PosSemidef) (b : ι → ℝ) :
    (∑ i, (A.transpose *ᵥ b) i ^ 2) ≤ ∑ i, b i ^ 2 := by
  have hA := real_matrix_norm_le_one_of_gram_cap A hCap
  have hAT : ‖A.transpose‖ = ‖A‖ := by simpa using Matrix.l2_opNorm_conjTranspose A
  have hVec := A.transpose.l2_opNorm_mulVec (WithLp.toLp 2 b)
  have hBound : ‖WithLp.toLp 2 (A.transpose *ᵥ b)‖ ≤ ‖WithLp.toLp 2 b‖ := by
    calc
      _ ≤ ‖A.transpose‖ * ‖WithLp.toLp 2 b‖ := hVec
      _ ≤ 1 * ‖WithLp.toLp 2 b‖ := mul_le_mul_of_nonneg_right (hAT.trans_le hA) (norm_nonneg _)
      _ = _ := one_mul _
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hSquare

theorem real_matrix_image_energy {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((A.transpose * A) *ᵥ x) = ∑ i, (A *ᵥ x) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

theorem real_affine_image_energy {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x b : ι → ℝ) :
    (∑ i, ((A *ᵥ x) i + b i) ^ 2) =
      (∑ i, (A *ᵥ x) i ^ 2) + 2 * (∑ i, (A.transpose *ᵥ b) i * x i) + ∑ i, b i ^ 2 := by
  have hCross : (∑ i, (A *ᵥ x) i * b i) = ∑ i, (A.transpose *ᵥ b) i * x i := by
    change (A *ᵥ x) ⬝ᵥ b = (A.transpose *ᵥ b) ⬝ᵥ x
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  calc
    _ = (∑ i, (A *ᵥ x) i ^ 2) + 2 * (∑ i, (A *ᵥ x) i * b i) + ∑ i, b i ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hCross]

end PeriodicBands
