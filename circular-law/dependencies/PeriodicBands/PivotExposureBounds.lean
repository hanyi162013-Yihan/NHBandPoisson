module

public import PeriodicBands.PivotExposureScale
public import PeriodicBands.PivotRelativeLogDetAssembly
public import PeriodicBands.SchurCorrectionGraphVolume

/-! # Quantitative bounds for the exact exposed pivot and its Schur correction -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem weighted_sixth_power_pivot_inverse_budget {N : ℕ} (hN : 2 ≤ N)
    (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val ≤ a.1.val →
      weightedSquareMinorScore Q ((N : ℝ) ^ 6) b ≤ weightedSquareMinorScore Q ((N : ℝ) ^ 6) a) :
    ‖(squareMinorMatrix Q a)⁻¹‖ * (N : ℝ) ^ 2 ≤ 1 / 2 := by
  have hPos : (0 : ℝ) < (N : ℝ) ^ 6 := by positivity
  have h := weighted_maximal_minor_inverse_operator_bound Q hPos a hMax
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg (N : ℝ))).trans
    (sixth_power_pivot_inverse_scale hN (Nat.le_of_lt_succ a.1.isLt)).1

theorem pivot_exposure_quantitative_bounds {N r s : ℕ} (hN : 2 ≤ N)
    (hDim : r + s = N) (hrs : r ≤ s) (K : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin s) ℂ) (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (hK : IsUnit K) (hBudget : ‖K⁻¹‖ * (N : ℝ) ^ 2 ≤ 1 / 2)
    (hX : ‖X‖ ≤ N) (hY : ‖Y‖ ≤ N) (hH : ‖H‖ ≤ (N : ℝ) ^ 2)
    (hLV : graphLogVolume (lowerBlockShear (-Y)) ≤ 2 * N * Real.log 2)
    (hUV : graphLogVolume (upperBlockShear (-X)) ≤ 2 * N * Real.log 2) :
    IsUnit (K + H.submatrix Sum.inl Sum.inl) ∧
      ‖(K + H.submatrix Sum.inl Sum.inl)⁻¹‖ ≤ 1 ∧
      graphLogVolume (pivotShearedExposure X Y H) ≤ graphLogVolume H + 4 * N * Real.log 2 ∧
      ‖pivotShearedExposure X Y H‖ ≤ (N : ℝ) ^ 6 ∧
      graphLogVolume (pivotExposedCorrection K X Y H) ≤ 3 * graphLogVolume H + 13 * N * Real.log 2 ∧
      ‖pivotExposedCorrection K X Y H‖ ≤ (N : ℝ) ^ 13 := by
  letI : LinearOrder (Fin r ⊕ Fin s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hNOne : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hSquare : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNOne
  have hInv : ‖K⁻¹‖ ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSquare (norm_nonneg K⁻¹)]
  have hBlock := matrix_submatrix_embedding_operator_norm_le
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s) H
  change ‖H.submatrix Sum.inl Sum.inl‖ ≤ ‖H‖ at hBlock
  have hSmall : ‖K⁻¹ * H.submatrix Sum.inl Sum.inl‖ ≤ 1 / 2 :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_left (hBlock.trans hH) (norm_nonneg K⁻¹)).trans hBudget)
  obtain ⟨hUnit, hInverse, _⟩ := small_relative_pivot_perturbation K (H.submatrix Sum.inl Sum.inl) hK hSmall
  have hKI : ‖(K + H.submatrix Sum.inl Sum.inl)⁻¹‖ ≤ 1 := hInverse.trans (by linarith)
  have hMGraph : graphLogVolume (pivotShearedExposure X Y H) ≤ graphLogVolume H + 4 * N * Real.log 2 := by
    have hOne := graphLogVolume_mul_le (lowerBlockShear (-Y) * H) (upperBlockShear (-X))
    have hTwo := graphLogVolume_mul_le (lowerBlockShear (-Y)) H
    change graphLogVolume (lowerBlockShear (-Y) * H * upperBlockShear (-X)) ≤ _
    nlinarith
  have hLN : ‖lowerBlockShear (-Y)‖ ≤ 2 + N := by
    have h := lower_block_shear_operator_norm_bound (-Y)
    rw [norm_neg] at h
    exact h.trans (by linarith)
  have hUN : ‖upperBlockShear (-X)‖ ≤ 2 + N := by
    have h := upper_block_shear_operator_norm_bound (-X)
    rw [norm_neg] at h
    exact h.trans (by linarith)
  have hMNorm : ‖pivotShearedExposure X Y H‖ ≤ (N : ℝ) ^ 6 := by
    calc
      _ ≤ ‖lowerBlockShear (-Y)‖ * ‖H‖ * ‖upperBlockShear (-X)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (2 + (N : ℝ)) * (N : ℝ) ^ 2 * (2 + (N : ℝ)) := by gcongr
      _ ≤ _ := pivot_exposure_polynomial_scale hN
  have hGGraph : graphLogVolume (pivotExposedCorrection K X Y H) ≤
      3 * graphLogVolume H + 13 * N * Real.log 2 := by
    have h := half_schur_correction_graph_volume hrs (pivotShearedExposure X Y H)
      (K + H.submatrix Sum.inl Sum.inl) hKI
    have hS : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    have hLog := mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    change graphLogVolume (pivotExposedCorrection K X Y H) ≤ _ at h
    nlinarith
  have hGNorm : ‖pivotExposedCorrection K X Y H‖ ≤ (N : ℝ) ^ 13 := by
    have h := half_schur_correction_operator_norm (pivotShearedExposure X Y H)
      (K + H.submatrix Sum.inl Sum.inl) hKI
    change ‖pivotExposedCorrection K X Y H‖ ≤ _ at h
    apply h.trans
    apply le_trans _ (pivot_correction_polynomial_scale hN)
    exact add_le_add hMNorm (pow_le_pow_left₀ (norm_nonneg _) hMNorm 2)
  exact ⟨hUnit, hKI, hMGraph, hMNorm, hGGraph, hGNorm⟩

end PeriodicBands
