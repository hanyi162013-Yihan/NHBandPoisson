module

public import PeriodicBands.InverseGraphVolume
public import PeriodicBands.GraphVolumeOperatorBudget
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # A small relative perturbation preserves a pivot and loses only linear log determinant -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem one_add_small_operator_bounds {w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (hA : ‖A‖ ≤ 1 / 2) :
    IsUnit (1 + A) ∧ ‖(1 + A)⁻¹‖ ≤ 2 ∧
      -(w : ℝ) / 2 * Real.log 5 ≤ Real.log ‖(1 + A).det‖ := by
  have hUnit : IsUnit (1 + A) := by
    have hSmall : ‖-A‖ < 1 := by rw [norm_neg]; linarith
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hSmall
  have hLower (x : EuclideanSpace ℂ (Fin w)) :
      ‖x‖ ≤ 2 * ‖(1 + A).toEuclideanLin x‖ := by
    have hMap : (1 + A).toEuclideanLin x = x + A.toEuclideanLin x := by
      simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_add,
        Matrix.toLin_one, LinearMap.add_apply, LinearMap.id_apply]
    have hBound : ‖A.toEuclideanLin x‖ ≤ 1 / 2 * ‖x‖ := by
      have h := (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A).le_opNorm x
      change ‖(Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A).toLinearMap x‖ ≤ ‖A‖ * ‖x‖ at h
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h
      exact h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    have h := norm_sub_le ((1 + A).toEuclideanLin x) (A.toEuclideanLin x)
    rw [hMap, add_sub_cancel_right] at h
    rw [hMap]
    linarith
  have hDet := (Matrix.isUnit_iff_isUnit_det (1 + A)).mp hUnit
  have hCompose (x : EuclideanSpace ℂ (Fin w)) :
      (1 + A).toEuclideanLin ((1 + A)⁻¹.toEuclideanLin x) = x := by
    have h := congrArg (fun B : Matrix (Fin w) (Fin w) ℂ => B.toEuclideanLin x)
      (Matrix.mul_nonsing_inv (1 + A) hDet)
    rw [to_euclidean_lin_mul, to_euclidean_lin_one] at h
    exact h
  have hInverse : ‖(1 + A)⁻¹‖ ≤ 2 := by
    change ‖(1 + A)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 2
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖(1 + A)⁻¹.toEuclideanLin x‖ ≤ 2 * ‖x‖
    simpa only [hCompose] using hLower ((1 + A)⁻¹.toEuclideanLin x)
  have hPoint (x : EuclideanSpace ℂ (Fin w)) :
      ‖(1 + A)⁻¹.toEuclideanLin x‖ ≤ 2 * ‖x‖ := by
    simpa only [hCompose] using hLower ((1 + A)⁻¹.toEuclideanLin x)
  have hVolume := graphLogVolume_pointwise_norm_budget (1 + A)⁻¹ (by norm_num : (0 : ℝ) ≤ 2) hPoint
  norm_num only [show (1 : ℝ) + 2 ^ 2 = 5 by norm_num] at hVolume
  have hIdentity := inverse_graphLogVolume_identity (1 + A) hUnit
  have hNonneg := graphLogVolume_nonneg (1 + A)
  exact ⟨hUnit, hInverse, by linarith⟩

theorem small_relative_pivot_perturbation {w : ℕ} (K H : Matrix (Fin w) (Fin w) ℂ)
    (hK : IsUnit K) (hSmall : ‖K⁻¹ * H‖ ≤ 1 / 2) :
    IsUnit (K + H) ∧ ‖(K + H)⁻¹‖ ≤ 2 * ‖K⁻¹‖ ∧
      Real.log ‖K.det‖ - (w : ℝ) / 2 * Real.log 5 ≤ Real.log ‖(K + H).det‖ := by
  let A := K⁻¹ * H
  obtain ⟨hUnit, hInverse, hLog⟩ := one_add_small_operator_bounds A hSmall
  have hKDet := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hFactor : K + H = K * (1 + A) := by
    dsimp only [A]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hKDet, Matrix.one_mul]
  have hFull : IsUnit (K + H) := by rw [hFactor]; exact hK.mul hUnit
  have hInvNorm : ‖(K + H)⁻¹‖ ≤ 2 * ‖K⁻¹‖ := by
    rw [hFactor, Matrix.mul_inv_rev]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hInverse (norm_nonneg _))
  have hUnitDet := (Matrix.isUnit_iff_isUnit_det (1 + A)).mp hUnit
  have hLogFactor : Real.log ‖(K + H).det‖ = Real.log ‖K.det‖ + Real.log ‖(1 + A).det‖ := by
    rw [hFactor, Matrix.det_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hKDet.ne_zero) (norm_ne_zero_iff.mpr hUnitDet.ne_zero)]
  exact ⟨hFull, hInvNorm, by rw [hLogFactor]; linarith⟩

end PeriodicBands
