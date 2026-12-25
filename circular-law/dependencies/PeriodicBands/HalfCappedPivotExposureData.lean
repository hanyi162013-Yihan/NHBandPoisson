module

public import PeriodicBands.CappedPivotVolumeSchurData
public import PeriodicBands.PivotExposureBounds

/-! # A constructed half-capped pivot discharges the deterministic exposure hypotheses -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem half_capped_pivot_exposure_data {N : ℕ} (hN : 2 ≤ N)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    ∃ a : SquareMinorLabel N, a.1.val ≤ N / 2 ∧
      ∃ rows cols : (Fin a.1.val ⊕ Fin (N - a.1.val)) ≃ Fin N,
      let K := squareMinorMatrix Q a
      let E := pivotSchurResidual Q a rows cols
      let X := pivotRightCorrection Q a cols
      let Y := pivotLeftCorrection Q a rows
      IsUnit K ∧ ‖K⁻¹‖ * (N : ℝ) ^ 2 ≤ 1 / 2 ∧
      Q.submatrix rows cols = lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X ∧
      graphLogVolume Q ≤ Real.log ‖K.det‖ + graphLogVolume E + 5 * N * Real.log 2 ∧
      ‖E‖ ≤ (N : ℝ) ^ 7 * Real.exp (2 * graphLogVolume Q / N) ∧
      ∀ H : Matrix (Fin a.1.val ⊕ Fin (N - a.1.val)) (Fin a.1.val ⊕ Fin (N - a.1.val)) ℂ,
        ‖H‖ ≤ (N : ℝ) ^ 2 →
        IsUnit (K + H.submatrix Sum.inl Sum.inl) ∧
          ‖K⁻¹ * H.submatrix Sum.inl Sum.inl‖ ≤ 1 / 2 ∧
          ‖(K + H.submatrix Sum.inl Sum.inl)⁻¹‖ ≤ 1 ∧
          graphLogVolume (pivotExposedCorrection K X Y H) ≤ 3 * graphLogVolume H + 13 * N * Real.log 2 ∧
          ‖pivotExposedCorrection K X Y H‖ ≤ (N : ℝ) ^ 13 ∧
          Real.log (1 + ‖E + pivotExposedCorrection K X Y H‖) ≤
            15 * Real.log N + 2 * graphLogVolume Q / N := by
  have hNPos : 0 < N := by omega
  have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hNPos
  have hNOne : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hWeight : (0 : ℝ) < (N : ℝ) ^ 6 := by positivity
  have hLarge : (N : ℝ) ≤ (N : ℝ) ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hNOne (by omega : 1 ≤ 6)
  obtain ⟨a, hCap, hScore, hMax, rows, cols, hRows, hCols, hDet, _, hBalance, hBelow, hAt⟩ :=
    half_capped_pivot_volume_schur_data hNPos Q hWeight hLarge
  let K := squareMinorMatrix Q a
  let E := pivotSchurResidual Q a rows cols
  let X := pivotRightCorrection Q a cols
  let Y := pivotLeftCorrection Q a rows
  have hK : IsUnit K := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
  have hDown : ∀ b : SquareMinorLabel N, b.1.val ≤ a.1.val →
      weightedSquareMinorScore Q ((N : ℝ) ^ 6) b ≤ weightedSquareMinorScore Q ((N : ℝ) ^ 6) a :=
    fun b hb => hMax b (hb.trans hCap)
  have hSame : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q ((N : ℝ) ^ 6) b ≤ weightedSquareMinorScore Q ((N : ℝ) ^ 6) a :=
    fun b hb => hDown b hb.le
  have hBudget := weighted_sixth_power_pivot_inverse_budget hN Q a hDown
  have hNorms := weighted_pivot_correction_operator_bounds Q hWeight a hScore hSame rows cols
  have hVolumes := pivot_elimination_shear_volume_bounds Q hWeight a hScore hSame rows cols hRows hCols
  have hLV : graphLogVolume (lowerBlockShear (-Y)) ≤ 2 * N * Real.log 2 := by
    have h := hVolumes.2.1
    rw [lower_block_shear_inverse] at h
    exact h
  have hUV : graphLogVolume (upperBlockShear (-X)) ≤ 2 * N * Real.log 2 := by
    have h := hVolumes.2.2.2
    rw [upper_block_shear_inverse] at h
    exact h
  have hDim : a.1.val + (N - a.1.val) = N := by omega
  have hHalf : a.1.val ≤ N - a.1.val := by omega
  have hV : 0 ≤ graphLogVolume Q := graphLogVolume_nonneg Q
  have hExp : 1 ≤ Real.exp (2 * graphLogVolume Q / N) := Real.one_le_exp_iff.mpr (by positivity)
  have hE : ‖E‖ ≤ (N : ℝ) ^ 7 * Real.exp (2 * graphLogVolume Q / N) := by
    rcases lt_or_eq_of_le hCap with hBelowCap | hAtCap
    · have h := hBelow hBelowCap
      have hPower : (N : ℝ) * (N : ℝ) ^ 6 = (N : ℝ) ^ 7 := by ring
      rw [hPower] at h
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hExp (pow_nonneg hNReal.le 7)])
    · exact (hAt hAtCap).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hNOne (by omega : 2 ≤ 7)) (Real.exp_pos _).le)
  refine ⟨a, hCap, rows, cols, hK, hBudget, pivot_ordered_factorization Q a hDet rows cols hRows hCols,
    ?_, hE, ?_⟩
  · have h := (abs_le.mp hBalance).2
    linarith
  · intro H hH
    obtain ⟨hUnit, hInverse, _, _, hGraph, hNorm⟩ := pivot_exposure_quantitative_bounds hN hDim hHalf
      K X Y H hK hBudget hNorms.1 hNorms.2 hH hLV hUV
    have hBlock := matrix_submatrix_embedding_operator_norm_le
      (Function.Embedding.inl : Fin a.1.val ↪ Fin a.1.val ⊕ Fin (N - a.1.val))
      (Function.Embedding.inl : Fin a.1.val ↪ Fin a.1.val ⊕ Fin (N - a.1.val)) H
    change ‖H.submatrix Sum.inl Sum.inl‖ ≤ ‖H‖ at hBlock
    have hSmall : ‖K⁻¹ * H.submatrix Sum.inl Sum.inl‖ ≤ 1 / 2 :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left (hBlock.trans hH) (norm_nonneg K⁻¹)).trans hBudget)
    exact ⟨hUnit, hSmall, hInverse, hGraph, hNorm, half_pivot_residual_norm_log_budget hN hV E _ hE hNorm⟩

end PeriodicBands
