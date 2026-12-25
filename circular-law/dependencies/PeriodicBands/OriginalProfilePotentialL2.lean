module

public import PeriodicBands.PrincipalReplacementProfile
public import PeriodicBands.PotentialAreaFailedEvent

/-! # Actual independent profile readouts have the uniform joint logarithmic-potential L2 budget -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem original_profile_energy_readout {ι Λ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Λ] (μ : Measure Λ) (laws : ι → ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (t : Λ → ι → ι → ℝ)
    (hRead : MeasurePreserving t μ (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))) :
    Integrable (fun q => matrixFrobeniusSq (varianceProfileMatrix S 0 (Function.uncurry (t q)))) μ ∧
      (∫ q, matrixFrobeniusSq (varianceProfileMatrix S 0 (Function.uncurry (t q))) ∂μ) = ∑ i, ∑ j, S i j := by
  have h := original_amplitude_energy_readout μ laws (fun i j => Real.sqrt (S i j)) t hRead
  simp_rw [original_profile_amplitude_matrix, Real.sq_sqrt (hS _ _)] at h
  exact h

theorem original_profile_potential_joint_L2 {ι Λ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (laws : ι → ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) {V : ℝ} (hRows : ∀ i, ∑ j, S i j ≤ V)
    (t : Λ → ι → ι → ℝ)
    (hRead : MeasurePreserving t μ (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))))
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun q : Λ × ℂ => normalizedLogDet (varianceProfileMatrix S 0 (Function.uncurry (t q.1))) q.2)
        (μ.prod (volume.restrict s)) ∧
      Integrable (fun q : Λ × ℂ => normalizedLogDet (varianceProfileMatrix S 0 (Function.uncurry (t q.1))) q.2 ^ 2)
        (μ.prod (volume.restrict s)) ∧
      (∫ q : Λ × ℂ, normalizedLogDet (varianceProfileMatrix S 0 (Function.uncurry (t q.1))) q.2 ^ 2
        ∂μ.prod (volume.restrict s)) ≤ potentialAreaSquareBudget s V := by
  let X := fun q => varianceProfileMatrix S 0 (Function.uncurry (t q))
  have hMeas : Measurable X := by
    have h := (original_amplitude_matrix_measurable (fun i j => Real.sqrt (S i j))).comp hRead.measurable
    simpa only [Function.comp_def, original_profile_amplitude_matrix] using h
  have hEnergy := original_profile_energy_readout μ laws S hS t hRead
  have hMean : (∫ q, matrixFrobeniusSq (X q) ∂μ) ≤ V * Fintype.card ι := by
    rw [hEnergy.2]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRows i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using h
  have h := random_potential_area_square_budget μ X hMeas hEnergy.1 hMean s hs hz2
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hLog : Integrable (fun q : Λ × ℂ => normalizedLogDet (X q.1) q.2) (μ.prod (volume.restrict s)) :=
    ((memLp_two_iff_integrable_sq (normalizedLogDet_random_joint_measurable hMeas).aestronglyMeasurable).mpr h.1).integrable (by norm_num)
  exact ⟨hLog, h.1, h.2⟩

end PeriodicBands
