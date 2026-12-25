module

public import PeriodicBands.FreshMiddleTransfer
public import PeriodicBands.PolarLeftInverseBudget

/-! # The actual middle-transfer polar shift has only positive graph costs -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem rectangular_graph_volume_left_frame_compression {w r k : ℕ}
    (L : Matrix (Fin w) (Fin r) ℂ) (X : Matrix (Fin w) (Fin k) ℂ)
    (hL : L.conjTranspose * L = 1) :
    rectangularGraphLogVolume (L.conjTranspose * X) ≤ rectangularGraphLogVolume X := by
  rw [← rectangularGraphLogVolume_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simpa only [rectangularGraphLogVolume_conjTranspose] using!
    rectangular_graph_volume_frame_compression X.conjTranspose L hL

theorem graphLogVolume_neg {r : ℕ} (D : Matrix (Fin r) (Fin r) ℂ) :
    graphLogVolume (-D) = graphLogVolume D := by
  simp only [graphLogVolume_eq_half_log_gramEnergy, BernoulliLinearAlgebra.gramEnergy,
    Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem graphLogVolume_sub_le {r : ℕ} (D E : Matrix (Fin r) (Fin r) ℂ) :
    graphLogVolume (D - E) ≤ graphLogVolume D + graphLogVolume E + (r : ℝ) * Real.log 2 := by
  simpa only [sub_eq_add_neg, graphLogVolume_neg, Fintype.card_fin] using! graphLogVolume_add_le D (-E)

theorem graphLogVolume_scalar_identity_energy {w : ℕ} (z : ℂ) :
    graphLogVolume (z • (1 : Matrix (Fin w) (Fin w) ℂ)) ≤ (w : ℝ) * ‖z‖ ^ 2 / 2 := by
  have h := graphLogVolume_le_half_energy (z • (1 : Matrix (Fin w) (Fin w) ℂ))
  have hEntry (i j : Fin w) : ‖(z • (1 : Matrix (Fin w) (Fin w) ℂ)) i j‖ ^ 2 =
      if i = j then ‖z‖ ^ 2 else 0 := by
    by_cases hij : i = j <;> simp [Matrix.smul_apply, Matrix.one_apply, hij]
  simp_rw [hEntry] at h
  simpa using h

theorem frame_polar_dimension_le {w r : ℕ} (Q : Matrix (Fin w) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : r ≤ w := by
  have hIso := framePolarIsometry_isometry Q hQ
  obtain ⟨I, hI, _⟩ := coisometry_has_nonsingular_column_minor (framePolarIsometry Q).conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using! hIso)
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I hI

theorem fresh_middle_actual_polar_shift_budget {w r : ℕ}
    (B C : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B)
    (hV : P.conjTranspose * P + Q.conjTranspose * Q = 1)
    (hW : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hQ : (Q.conjTranspose * Q).PosDef) (hS : (S.conjTranspose * S).PosDef) :
    graphLogVolume (freshMiddlePolarShift C P (framePolarIsometry Q) R
      (framePolarIsometry (B⁻¹.conjTranspose * S)) (framePolarFactor Q)
        (framePolarFactor (B⁻¹.conjTranspose * S)) z) ≤
      lowerFrameHeight Q + lowerFrameHeight S + graphLogVolume B + graphLogVolume C +
        (r : ℝ) + (w : ℝ) * ‖z‖ ^ 2 / 2 + 2 * (r : ℝ) * Real.log 2 := by
  let L := framePolarIsometry (B⁻¹.conjTranspose * S)
  let Q₀ := framePolarIsometry Q
  let EQ := framePolarFactor Q
  let EL := framePolarFactor (B⁻¹.conjTranspose * S)
  have hrw := frame_polar_dimension_le Q hQ
  have hH := transformed_frame_gram_posDef B S hB hS
  have hLIso : L.conjTranspose * L = 1 := framePolarIsometry_isometry _ hH
  have hQIso : Q₀.conjTranspose * Q₀ = 1 := framePolarIsometry_isometry Q hQ
  have hFirst : graphLogVolume (L.conjTranspose * C * P * EQ⁻¹) ≤ graphLogVolume C + lowerFrameHeight Q := by
    have hCompress := rectangular_graph_volume_left_frame_compression L (C * (P * EQ⁻¹)) hLIso
    have hProduct := rectangular_graph_volume_square_left_mul hrw C (P * EQ⁻¹)
    have hHeight := lower_frame_height_graph_identity P Q hV hQ
    have hTop : rectangularGraphLogVolume (P * EQ⁻¹) = lowerFrameHeight Q := hHeight.symm
    rw [hTop] at hProduct
    rw [rectangularGraphLogVolume_square_eq] at hCompress
    simpa only [Matrix.mul_assoc] using! hCompress.trans hProduct
  have hRGraph : rectangularGraphLogVolume R ≤ (r : ℝ) / 2 := by
    have hEnergy := split_frame_lower_energy_le S R (by simpa only [add_comm] using! hW)
    exact (rectangular_graph_volume_energy_le R).trans (div_le_div_of_nonneg_right hEnergy (by norm_num))
  have hSecond : graphLogVolume (EL⁻¹ * R.conjTranspose * Q₀) ≤
      lowerFrameHeight S + graphLogVolume B + (r : ℝ) := by
    have hProduct := graphLogVolume_mul_le EL⁻¹ (R.conjTranspose * Q₀)
    have hCompress := rectangular_graph_volume_frame_compression R.conjTranspose Q₀ hQIso
    rw [rectangularGraphLogVolume_square_eq, rectangularGraphLogVolume_conjTranspose] at hCompress
    have hELCost := inverse_left_polar_factor_budget_D22 B R S hB hW hS
    change graphLogVolume EL⁻¹ ≤ _ at hELCost
    simp only [Matrix.mul_assoc] at *
    linarith
  have hThird : graphLogVolume (z • (L.conjTranspose * Q₀)) ≤ (w : ℝ) * ‖z‖ ^ 2 / 2 := by
    have hCompress := two_frame_compression_graph_volume_le L Q₀ hLIso hQIso (z • (1 : Matrix (Fin w) (Fin w) ℂ))
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rectangularGraphLogVolume_square_eq] at hCompress
    exact hCompress.trans (graphLogVolume_scalar_identity_energy z)
  have hSum := graphLogVolume_sub_le
    (L.conjTranspose * C * P * EQ⁻¹ - EL⁻¹ * R.conjTranspose * Q₀) (z • (L.conjTranspose * Q₀))
  have hPair := graphLogVolume_sub_le (L.conjTranspose * C * P * EQ⁻¹) (EL⁻¹ * R.conjTranspose * Q₀)
  change graphLogVolume (L.conjTranspose * C * P * EQ⁻¹ - EL⁻¹ * R.conjTranspose * Q₀ - z • (L.conjTranspose * Q₀)) ≤ _
  linarith

end PeriodicBands
