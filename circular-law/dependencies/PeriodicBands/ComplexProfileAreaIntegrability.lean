module

public import PeriodicBands.ComplexRegularizationGapArea
public import PeriodicBands.ComplexProfilePotentialL2

/-! # Complex profile logarithms and regularized logarithms are integrable in probability times planar area -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_profile_normalized_log_area_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun q : (Fin M × Fin M → ℂ) × ℂ =>
      normalizedLogDet (complexVarianceProfileMatrix S 0 q.1) q.2)
      ((complexFlatEntryMeasure laws).prod (volume.restrict s)) := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hMean : (∫ x, matrixFrobeniusSq (complexVarianceProfileMatrix S 0 x)
      ∂complexFlatEntryMeasure laws) ≤ V * Fintype.card (Fin M) := by
    rw [complex_profile_noise_energy_mean laws S hS, Fintype.card_fin]
    exact hTotal
  have hSquare := random_potential_area_square_budget (complexFlatEntryMeasure laws)
    (complexVarianceProfileMatrix S 0) (complexVarianceProfileMatrix_measurable S 0)
    (complex_profile_energy_integrable laws S 0) hMean s hs hz2
  exact ((memLp_two_iff_integrable_sq
    (normalizedLogDet_random_joint_measurable (complexVarianceProfileMatrix_measurable S 0)).aestronglyMeasurable).mpr
      hSquare.1).integrable (by norm_num)

theorem complex_profile_shifted_energy_area_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun q : (Fin M × Fin M → ℂ) × ℂ => matrixFrobeniusSq
      (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2))
      ((complexFlatEntryMeasure laws).prod (volume.restrict s)) := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hNoise := (complex_profile_energy_integrable laws S 0).comp_fst (volume.restrict s)
  have hZ := hz2.comp_snd (complexFlatEntryMeasure laws)
  have hMajor : Integrable (fun q : (Fin M × Fin M → ℂ) × ℂ =>
      2 * matrixFrobeniusSq (complexVarianceProfileMatrix S 0 q.1) + 2 * (M : ℝ) * ‖q.2‖ ^ 2)
      ((complexFlatEntryMeasure laws).prod (volume.restrict s)) :=
    (hNoise.const_mul 2).add (hZ.const_mul (2 * (M : ℝ)))
  have hMeas : Measurable (fun q : (Fin M × Fin M → ℂ) × ℂ =>
      matrixFrobeniusSq (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2)) :=
    matrix_frobenius_sq_measurable _
      (((complexVarianceProfileMatrix_measurable S 0).comp measurable_fst).sub
        (matrix_scalar_measurable.comp measurable_snd))
  apply hMajor.mono_nonneg hMeas.aestronglyMeasurable
    (ae_of_all _ (fun q => matrixFrobeniusSq_nonneg _))
  exact ae_of_all _ (fun q => by
    simpa only [matrixFrobeniusSq_scalar, Fintype.card_fin, mul_assoc, mul_left_comm] using
      matrixFrobeniusSq_sub_le (complexVarianceProfileMatrix S 0 q.1) (Matrix.scalar (Fin M) q.2))

theorem complex_profile_regularized_log_area_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun q : (Fin M × Fin M → ℂ) × ℂ => regularizedLogDet
      (complexVarianceProfileMatrix S 0 q.1 - Matrix.scalar (Fin M) q.2) η)
      ((complexFlatEntryMeasure laws).prod (volume.restrict s)) := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  exact integrable_regularizedLogDet _ _
    (((complexVarianceProfileMatrix_measurable S 0).comp measurable_fst).sub
      (matrix_scalar_measurable.comp measurable_snd))
    (complex_profile_shifted_energy_area_integrable hM laws S s hs hz2) hη

end PeriodicBands
