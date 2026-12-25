module

public import PeriodicBands.InverseSingularQuantiles
public import PeriodicBands.EuclideanMatrixAlgebra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Exact reversal for the actual nonsingular matrix inverse -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_inverse_singular_quantile_product (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (j : Fin (Fintype.card ι)) :
    matrixSingularValues A⁻¹ j * matrixSingularValues A (Fintype.card ι - j.val - 1) = 1 := by
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hTS : A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin = LinearMap.id := by
    rw [← to_euclidean_lin_mul, Matrix.mul_nonsing_inv A hDet, to_euclidean_lin_one]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by simp
  simpa only [matrixSingularValues, mul_comm] using
    inverse_singular_quantile_product A.toEuclideanLin A⁻¹.toEuclideanLin hTS hn j

theorem matrix_inverse_singular_quantile_upper (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (j : Fin (Fintype.card ι)) {t : ℝ} (ht : 0 < t)
    (hLower : t ≤ matrixSingularValues A (Fintype.card ι - j.val - 1)) :
    matrixSingularValues A⁻¹ j ≤ 1 / t := by
  apply (le_div_iff₀ ht).mpr
  have h := mul_le_mul_of_nonneg_left hLower (A⁻¹.toEuclideanLin.singularValues_nonneg j)
  change matrixSingularValues A⁻¹ j * t ≤
    matrixSingularValues A⁻¹ j * matrixSingularValues A (Fintype.card ι - j.val - 1) at h
  rwa [matrix_inverse_singular_quantile_product A hA j] at h

theorem matrix_singular_quantile_lower_of_inverse_upper (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (j : Fin (Fintype.card ι)) {K : ℝ} (hK : 0 < K)
    (hUpper : matrixSingularValues A⁻¹ j ≤ K) :
    1 / K ≤ matrixSingularValues A (Fintype.card ι - j.val - 1) := by
  apply (div_le_iff₀ hK).mpr
  have h := mul_le_mul_of_nonneg_right hUpper
    (A.toEuclideanLin.singularValues_nonneg (Fintype.card ι - j.val - 1))
  change matrixSingularValues A⁻¹ j * matrixSingularValues A (Fintype.card ι - j.val - 1) ≤
    K * matrixSingularValues A (Fintype.card ι - j.val - 1) at h
  rw [matrix_inverse_singular_quantile_product A hA j] at h
  simpa only [mul_comm] using h

end PeriodicBands
