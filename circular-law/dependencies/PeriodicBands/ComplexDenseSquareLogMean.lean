module

public import PeriodicBands.ComplexDeterminantSecondMoment
public import PeriodicBands.DenseSquareLogMean

/-! # The exact complex-law mean energy depends only on weight moduli -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexDenseSquareMeanEnergy {w : ℕ} (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  determinantRowChoiceEnergy (fun i j => θ i j / (Real.sqrt w : ℂ)) D

def complexDenseSquareLogMean {w : ℕ} (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  Real.log (complexDenseSquareMeanEnergy θ D) / 2

theorem complex_dense_square_mean_energy_moduli {w : ℕ} (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    complexDenseSquareMeanEnergy θ D = denseSquareMeanEnergy (fun i j => ‖θ i j‖) D := by
  unfold complexDenseSquareMeanEnergy
  rw [row_choice_energy_eq_permanent_minor_sum, dense_square_mean_energy_permanent]
  congr 1
  ext i j
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg w)]

theorem complex_dense_square_mean_energy_actual {w : ℕ}
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    (∫ x, ‖(complexRectangularNoise θ x + D).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      complexDenseSquareMeanEnergy θ D := complex_noise_determinant_second_moment laws θ D

theorem complex_dense_square_mean_energy_positive {w : ℕ} (hw : 0 < w)
    (θ : Fin w → Fin w → ℂ) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U) (D : Matrix (Fin w) (Fin w) ℂ) :
    0 < complexDenseSquareMeanEnergy θ D := by
  rw [complex_dense_square_mean_energy_moduli]
  exact dense_square_mean_energy_positive hw _ hell hU hθ D

theorem complex_dense_square_log_mean_graph_bound {w : ℕ} (hw : 0 < w)
    (θ : Fin w → Fin w → ℂ) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U) (D : Matrix (Fin w) (Fin w) ℂ) :
    |complexDenseSquareLogMean θ D - graphLogVolume D| ≤ denseMomentWeightCost ell U / 2 * w := by
  unfold complexDenseSquareLogMean
  rw [complex_dense_square_mean_energy_moduli]
  exact dense_square_log_mean_graph_bound hw _ hell hU hθ D

theorem complex_dense_square_mean_energy_continuous {w : ℕ} (θ : Fin w → Fin w → ℂ) :
    Continuous (complexDenseSquareMeanEnergy θ) := by
  have hEq : complexDenseSquareMeanEnergy θ = denseSquareMeanEnergy (fun i j => ‖θ i j‖) :=
    funext (complex_dense_square_mean_energy_moduli θ)
  rw [hEq]
  exact dense_square_mean_energy_continuous _

theorem complex_dense_square_log_mean_measurable {w : ℕ} (θ : Fin w → Fin w → ℂ) :
    Measurable (complexDenseSquareLogMean θ) :=
  (Real.measurable_log.comp (complex_dense_square_mean_energy_continuous θ).measurable).div_const 2

end PeriodicBands
