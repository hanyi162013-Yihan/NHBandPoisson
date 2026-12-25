module

public import PeriodicBands.LogEnergyUpperLoss
public import PeriodicBands.ComplexDenseSquareLogMean

/-! # Actual original deformed squares have the universal one-half reverse log-energy loss -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_noise_deformed_det_square_integrable {w : ℕ}
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    Integrable (fun x => ‖(complexRectangularNoise θ x + D).det‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have hMatrix (x : Fin w → Fin w → ℂ) : complexRectangularNoise θ x + D =
      (fun i j => θ i j / (Real.sqrt w : ℂ) * x i j + D i j) := by
    ext i j
    simp only [complexRectangularNoise, Matrix.add_apply, div_mul_eq_mul_div]
  simp_rw [hMatrix]
  exact complex_deformed_determinant_square_integrable laws _ D

theorem complex_square_upper_log_loss {w : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let f := fun x => ‖(complexRectangularNoise θ x + D).det‖ ^ 2
    let Q := ∫ x, f x ∂μ
    Integrable (fun x => relativePositiveLogEnergy (f x) Q) μ ∧
      (∫ x, relativePositiveLogEnergy (f x) Q ∂μ) ≤ 1 / 2 := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let f := fun x => ‖(complexRectangularNoise θ x + D).det‖ ^ 2
  let Q := ∫ x, f x ∂μ
  have hMatrix : Measurable (fun x => complexRectangularNoise θ x + D) :=
    ((complex_rectangular_noise_continuous θ).add continuous_const).measurable
  have hf : Measurable f := (continuous_id.matrix_det.measurable.comp hMatrix).norm.pow_const 2
  have hInt := complex_noise_deformed_det_square_integrable laws θ D
  have hQ : 0 < Q := by
    change 0 < ∫ x, ‖(complexRectangularNoise θ x + D).det‖ ^ 2 ∂μ
    rw [complex_dense_square_mean_energy_actual]
    exact complex_dense_square_mean_energy_positive hw θ hell hU hθ D
  exact ⟨relative_positive_log_energy_integrable μ f hf hInt (fun _ => sq_nonneg _) hQ,
    relative_positive_log_energy_integral_bound μ f hf hInt (fun _ => sq_nonneg _) hQ rfl⟩

end PeriodicBands
