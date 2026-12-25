module

public import PeriodicBands.ComplexPrincipalCommonCenter
public import PeriodicBands.ProbabilityAreaBudgets
public import PeriodicBands.PrincipalReverseLossArea
public import PeriodicBands.ComplexLogMeanDeficitSquare

/-! # The actual principal relative energy loss is integrable over sample times area -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem complex_principal_relative_energy_loss_measurable {w m : ℕ}
    (θ : Fin w → Fin w → ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) :
    Measurable (fun q : (Fin w → Fin w → ℂ) × ℂ =>
      relativePositiveLogEnergy (‖(complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2).det‖ ^ 2)
        (complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E q.2))) := by
  have hD := principal_schur_deformation_measurable B C E
  have hA : Measurable (fun q : (Fin w → Fin w → ℂ) × ℂ => complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2) :=
    ((complex_rectangular_noise_continuous θ).measurable.comp measurable_fst).add (hD.comp measurable_snd)
  have hF := (continuous_id.matrix_det.measurable.comp hA).norm.pow_const 2
  have hM : Measurable (fun q : (Fin w → Fin w → ℂ) × ℂ => complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E q.2)) :=
    (complex_dense_square_mean_energy_continuous θ).measurable.comp (hD.comp measurable_snd)
  exact (measurable_const.max (Real.measurable_log.comp (hF.div hM))).div_const 2

theorem complex_principal_relative_energy_loss_area {w m : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (s : Set ℂ) (hs : volume s ≠ ∞) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let R := fun q : (Fin w → Fin w → ℂ) × ℂ =>
      relativePositiveLogEnergy (‖(complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2).det‖ ^ 2)
        (complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E q.2))
    Integrable R (μ.prod (volume.restrict s)) ∧ (∫ q, R q ∂μ.prod (volume.restrict s)) ≤ volume.real s / 2 := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let R := fun q : (Fin w → Fin w → ℂ) × ℂ =>
    relativePositiveLogEnergy (‖(complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2).det‖ ^ 2)
      (complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E q.2))
  have hEach (z : ℂ) := complex_square_common_center_upper_loss hw laws θ hell hU hθ (principalSchurDeformation B C E z)
  have h := probability_times_area_integral_bound μ (volume.restrict s) R
    (complex_principal_relative_energy_loss_measurable θ B C E)
    (fun q => (relative_positive_log_energy_bounds (sq_nonneg _)
      (complex_dense_square_mean_energy_positive hw θ hell hU hθ _)).1)
    (fun z => (hEach z).1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun z => (hEach z).2)
  refine ⟨h.1, ?_⟩
  have hBound := h.2
  have hArea : ((volume : Measure ℂ).restrict s).real Set.univ = volume.real s := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  rw [hArea] at hBound
  simpa only [mul_one_div] using hBound

end PeriodicBands
