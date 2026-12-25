module

public import PeriodicBands.LogEnergyUpperLoss
public import PeriodicBands.DenseSecondMomentScale
public import PeriodicBands.OriginalTwoFrameNoise

/-! # Actual original deformed squares have the universal one-half reverse log-energy loss -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem original_noise_deformed_det_square_integrable {w : ℕ}
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    Integrable (fun x => ‖(originalRectangularNoise θ x + D).det‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have hMatrix (x : Fin w → Fin w → ℝ) : originalRectangularNoise θ x + D =
      (fun i j => ((θ i j / Real.sqrt w : ℝ) : ℂ) * (x i j : ℂ) + D i j) := by
    ext i j
    simp only [originalRectangularNoise, Matrix.add_apply, ← Complex.ofReal_mul]
    congr 1
    ring
  simp_rw [hMatrix]
  exact original_deformed_determinant_square_integrable laws _ D

theorem original_square_upper_log_loss {w : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, θ i j ∈ Set.Icc ell U)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let f := fun x => ‖(originalRectangularNoise θ x + D).det‖ ^ 2
    let Q := ∫ x, f x ∂μ
    Integrable (fun x => relativePositiveLogEnergy (f x) Q) μ ∧
      (∫ x, relativePositiveLogEnergy (f x) Q ∂μ) ≤ 1 / 2 := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let f := fun x => ‖(originalRectangularNoise θ x + D).det‖ ^ 2
  let Q := ∫ x, f x ∂μ
  have hMatrix : Measurable (fun x => originalRectangularNoise θ x + D) :=
    ((originalRectangularNoise_continuous θ).add continuous_const).measurable
  have hf : Measurable f := (continuous_id.matrix_det.measurable.comp hMatrix).norm.pow_const 2
  have hInt := original_noise_deformed_det_square_integrable laws θ D
  have hQ : 0 < Q := by
    change 0 < ∫ x, ‖(originalRectangularNoise θ x + D).det‖ ^ 2 ∂μ
    rw [original_noise_determinant_second_moment_minors]
    exact dense_second_moment_pos hell hU hw θ hθ D
  exact ⟨relative_positive_log_energy_integrable μ f hf hInt (fun _ => sq_nonneg _) hQ,
    relative_positive_log_energy_integral_bound μ f hf hInt (fun _ => sq_nonneg _) hQ rfl⟩

end PeriodicBands
