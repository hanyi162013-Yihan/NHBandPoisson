module

public import PeriodicBands.RectangularGraphComparison
public import PeriodicBands.OriginalShiftedEnergy

/-! # The polar numerator has no inverse-panel energy cost -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem rectangular_graph_volume_energy_le_any {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Y : Matrix ι κ ℂ) :
    rectangularGraphLogVolume Y ≤ (∑ i, ∑ j, ‖Y i j‖ ^ 2) / 2 := by
  have hH := Matrix.posSemidef_conjTranspose_mul_self Y
  have hPositive := (RCLike.pos_iff.mp (Matrix.PosDef.one.add_posSemidef hH).det_pos).1
  change 0 < (1 + Y.conjTranspose * Y).det.re at hPositive
  have hLog := Real.log_le_log hPositive (positive_det_one_add_le_exp_trace _ hH)
  rw [Real.log_exp, rectangular_gram_trace_energy] at hLog
  rw [rectangularGraphLogVolume_column_gram]
  linarith

theorem zero_top_stacked_graph_volume {w r : ℕ} (D : Matrix (Fin w) (Fin r) ℂ) :
    rectangularGraphLogVolume (Matrix.fromRows (0 : Matrix (Fin w) (Fin r) ℂ) D) = rectangularGraphLogVolume D := by
  rw [rectangularGraphLogVolume_column_gram, rectangularGraphLogVolume_column_gram,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add]

theorem scalar_identity_frobenius_energy {w : ℕ} (z : ℂ) :
    matrixFrobeniusSq (z • (1 : Matrix (Fin w) (Fin w) ℂ)) = (w : ℝ) * ‖z‖ ^ 2 := by
  have hEntry (i j : Fin w) : ‖(z • (1 : Matrix (Fin w) (Fin w) ℂ)) i j‖ ^ 2 =
      if i = j then ‖z‖ ^ 2 else 0 := by
    by_cases hij : i = j <;> simp [Matrix.smul_apply, Matrix.one_apply, hij]
  unfold matrixFrobeniusSq
  simp_rw [hEntry]
  simp

theorem scalar_shift_frobenius_energy_bound {w : ℕ} (Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) :
    matrixFrobeniusSq (Z - z • 1) ≤ 2 * matrixFrobeniusSq Z + 2 * (w : ℝ) * ‖z‖ ^ 2 := by
  have h := matrix_entry_energy_shift_bound Z (-(z • (1 : Matrix (Fin w) (Fin w) ℂ)))
  have hNeg : (∑ i, ∑ j, ‖(-(z • (1 : Matrix (Fin w) (Fin w) ℂ))) i j‖ ^ 2) =
      matrixFrobeniusSq (z • (1 : Matrix (Fin w) (Fin w) ℂ)) := by simp only [Matrix.neg_apply, norm_neg, matrixFrobeniusSq]
  rw [hNeg, scalar_identity_frobenius_energy] at h
  simpa only [sub_eq_add_neg, matrixFrobeniusSq, mul_assoc] using! h

theorem middle_polar_numerator_graph_budget {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (R S : Matrix (Fin w) (Fin r) ℂ) (hB : IsUnit B)
    (hFrame : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hS : (S.conjTranspose * S).PosDef) :
    rectangularGraphLogVolume (middlePolarNumerator B C Z z R S) ≤
      lowerFrameHeight S + graphLogVolume B + (r : ℝ) / 2 + matrixFrobeniusSq C / 2 +
        matrixFrobeniusSq Z + (w : ℝ) * ‖z‖ ^ 2 + 2 * (w : ℝ) * Real.log 2 := by
  let L := framePolarIsometry (B⁻¹.conjTranspose * S)
  let EL := framePolarFactor (B⁻¹.conjTranspose * S)
  let A : Matrix (Fin w ⊕ Fin w) (Fin r) ℂ := Matrix.fromRows 0 (R * EL⁻¹)
  let D : Matrix (Fin w ⊕ Fin w) (Fin r) ℂ :=
    Matrix.fromRows (-(C.conjTranspose * L)) (-((Z - z • 1).conjTranspose * L))
  have hH := transformed_frame_gram_posDef B S hB hS
  have hL : L.conjTranspose * L = 1 := framePolarIsometry_isometry _ hH
  have hrw := frame_polar_dimension_le S hS
  have hrCard : r ≤ Fintype.card (Fin w ⊕ Fin w) := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hSplit : middlePolarNumerator B C Z z R S = A + D := by
    ext i j
    rcases i with i | i <;> simp [A, D, L, EL, middlePolarNumerator, Matrix.fromRows, sub_eq_add_neg]
  have hA : rectangularGraphLogVolume A ≤ graphLogVolume EL⁻¹ := by
    dsimp only [A]
    rw [zero_top_stacked_graph_volume]
    exact split_frame_right_product_graph_bound S R (by simpa only [add_comm] using! hFrame) EL⁻¹
  have hC := orthonormal_frame_noise_energy_le C.conjTranspose L hL
  have hZ := orthonormal_frame_noise_energy_le (Z - z • 1).conjTranspose L hL
  have hD : rectangularGraphLogVolume D ≤ (matrixFrobeniusSq C + matrixFrobeniusSq (Z - z • 1)) / 2 := by
    have hEnergy : (∑ i, ∑ j, ‖D i j‖ ^ 2) ≤ matrixFrobeniusSq C + matrixFrobeniusSq (Z - z • 1) := by
      simp only [D, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, norm_neg]
      have hSum := add_le_add hC hZ
      change _ ≤ matrixFrobeniusSq C.conjTranspose + matrixFrobeniusSq (Z - z • 1).conjTranspose at hSum
      simpa only [matrixFrobeniusSq_conjTranspose] using hSum
    exact (rectangular_graph_volume_energy_le_any D).trans (div_le_div_of_nonneg_right hEnergy (by norm_num))
  have hSum := rectangular_graph_volume_add_le_card A D hrCard
  have hEL := inverse_left_polar_factor_budget_D22 B R S hB hFrame hS
  change graphLogVolume EL⁻¹ ≤ _ at hEL
  have hShift := scalar_shift_frobenius_energy_bound Z z
  rw [← hSplit] at hSum
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hSum
  linarith

theorem middle_polar_numerator_gram_budget {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (R S : Matrix (Fin w) (Fin r) ℂ) (hB : IsUnit B) (hC : IsUnit C)
    (hFrame : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hS : (S.conjTranspose * S).PosDef) :
    frameGramLogVolume (middlePolarNumerator B C Z z R S) ≤
      lowerFrameHeight S + graphLogVolume B + (r : ℝ) / 2 + matrixFrobeniusSq C / 2 +
        matrixFrobeniusSq Z + (w : ℝ) * ‖z‖ ^ 2 + 2 * (w : ℝ) * Real.log 2 :=
  (frame_gram_log_volume_le_graph _ (middle_polar_numerator_gram_posDef B C Z z R S hB hC hS)).trans
    (middle_polar_numerator_graph_budget B C Z z R S hB hFrame hS)

end PeriodicBands
