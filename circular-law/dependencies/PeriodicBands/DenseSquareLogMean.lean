module

public import PeriodicBands.DenseSecondMomentScale
public import PeriodicBands.OriginalSquareUpperLogLoss

/-! # A continuous, law-independent second-moment center for a complete deformed square -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def denseSquareMeanEnergy {w : ℕ} (θ : Fin w → Fin w → ℝ) (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  determinantRowChoiceEnergy (fun i j => ((θ i j / Real.sqrt w : ℝ) : ℂ)) D

def denseSquareLogMean {w : ℕ} (θ : Fin w → Fin w → ℝ) (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  Real.log (denseSquareMeanEnergy θ D) / 2

theorem row_choice_determinant_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (a : ι → Option ι) :
    Continuous (fun D : Matrix ι ι ℂ => rowChoiceDeterminant K D a) := by
  have hMat : Continuous (fun D : Matrix ι ι ℂ => (fun i => rowChoiceVector K D i (a i) : Matrix ι ι ℂ)) := by
    apply continuous_matrix
    intro i j
    cases ha : a i with
    | none => simp only [ha, rowChoiceVector]; fun_prop
    | some k => simp only [ha, rowChoiceVector]; exact continuous_const
  exact hMat.matrix_det

theorem dense_square_mean_energy_continuous {w : ℕ} (θ : Fin w → Fin w → ℝ) :
    Continuous (denseSquareMeanEnergy θ) := by
  unfold denseSquareMeanEnergy determinantRowChoiceEnergy
  apply continuous_finset_sum
  intro a _
  exact (row_choice_determinant_continuous _ a).norm.pow 2

theorem dense_square_mean_energy_permanent {w : ℕ}
    (θ : Fin w → Fin w → ℝ) (D : Matrix (Fin w) (Fin w) ℂ) :
    denseSquareMeanEnergy θ D = deformedDeterminantSecondMoment (fun i j => θ i j ^ 2 / w) D := by
  unfold denseSquareMeanEnergy
  rw [row_choice_energy_eq_permanent_minor_sum]
  congr 1
  ext i j
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg w)]

theorem dense_square_mean_energy_actual {w : ℕ} (laws : Fin w → Fin w → RealEntryLaw)
    (θ : Fin w → Fin w → ℝ) (D : Matrix (Fin w) (Fin w) ℂ) :
    (∫ x, ‖(originalRectangularNoise θ x + D).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = denseSquareMeanEnergy θ D :=
  original_noise_determinant_second_moment laws θ D

theorem dense_square_mean_energy_positive {w : ℕ} (hw : 0 < w)
    (θ : Fin w → Fin w → ℝ) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell U) (D : Matrix (Fin w) (Fin w) ℂ) :
    0 < denseSquareMeanEnergy θ D := by
  rw [dense_square_mean_energy_permanent]
  exact dense_second_moment_pos hell hU hw θ hθ D

theorem dense_square_log_mean_graph_bound {w : ℕ} (hw : 0 < w)
    (θ : Fin w → Fin w → ℝ) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell U) (D : Matrix (Fin w) (Fin w) ℂ) :
    |denseSquareLogMean θ D - graphLogVolume D| ≤ denseMomentWeightCost ell U / 2 * w := by
  unfold denseSquareLogMean
  rw [dense_square_mean_energy_permanent]
  exact dense_second_moment_log_scale hell hU hw θ hθ D

theorem dense_square_log_mean_measurable {w : ℕ} (θ : Fin w → Fin w → ℝ) :
    Measurable (denseSquareLogMean θ) :=
  (Real.measurable_log.comp (dense_square_mean_energy_continuous θ).measurable).div_const 2

end PeriodicBands
