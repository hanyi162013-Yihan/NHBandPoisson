module

public import PeriodicBands.RegularizedEntryLipschitz
public import PeriodicBands.RegularizedLogSquare
public import PeriodicBands.OriginalShiftedEnergy

/-! # Original independent finite-variance arrays have square-integrable regularized logs -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalFlatEntryMeasure (laws : ι × ι → RealEntryLaw) : Measure (ι × ι → ℝ) :=
  Measure.pi (fun p => (laws p).law)

instance originalFlatEntryMeasure_isProbabilityMeasure (laws : ι × ι → RealEntryLaw) :
    IsProbabilityMeasure (originalFlatEntryMeasure laws) := by unfold originalFlatEntryMeasure; infer_instance

theorem original_flat_coordinate_square_integrable (laws : ι × ι → RealEntryLaw) (p : ι × ι) :
    Integrable (fun x => x p ^ 2) (originalFlatEntryMeasure laws) :=
  (measurePreserving_eval (fun p => (laws p).law) p).integrable_comp_of_integrable (laws p).square_integrable

theorem original_flat_coordinate_square_mean (laws : ι × ι → RealEntryLaw) (p : ι × ι) :
    (∫ x, x p ^ 2 ∂originalFlatEntryMeasure laws) = 1 := by
  have h := EllipticLaw.integral_comp_measurePreserving (measurePreserving_eval (fun p => (laws p).law) p)
    (g := fun x : ℝ => x ^ 2) ((measurable_id.pow_const 2).aestronglyMeasurable)
  exact h.trans (laws p).variance

theorem original_profile_noise_entry_square_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x => ‖varianceProfileMatrix S 0 x i j‖ ^ 2) (originalFlatEntryMeasure laws) := by
  simpa only [varianceProfileMatrix, Matrix.zero_apply, add_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow] using
      (original_flat_coordinate_square_integrable laws (i, j)).const_mul (Real.sqrt (S i j) ^ 2)

theorem original_profile_entry_square_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun x => ‖varianceProfileMatrix S D x i j‖ ^ 2) (originalFlatEntryMeasure laws) := by
  have hBound : Integrable (fun x => 2 * ‖varianceProfileMatrix S 0 x i j‖ ^ 2 + 2 * ‖D i j‖ ^ 2)
      (originalFlatEntryMeasure laws) :=
    ((original_profile_noise_entry_square_integrable laws S i j).const_mul 2).add (integrable_const _)
  have hMeas : Measurable (fun x => ‖varianceProfileMatrix S D x i j‖ ^ 2) := by
    unfold varianceProfileMatrix
    fun_prop
  apply hBound.mono_nonneg hMeas.aestronglyMeasurable (ae_of_all _ (fun x => sq_nonneg _))
  apply ae_of_all
  intro x
  simpa only [varianceProfileMatrix, Matrix.zero_apply, add_zero] using
    complex_norm_add_square_bound (((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ)) (D i j)

theorem original_profile_energy_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) :
    Integrable (fun x => EllipticLaw.matrixFrobeniusSq (varianceProfileMatrix S D x))
      (originalFlatEntryMeasure laws) := by
  unfold EllipticLaw.matrixFrobeniusSq
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => original_profile_entry_square_integrable laws S D i j))

theorem original_profile_noise_energy_mean (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    (∫ x, EllipticLaw.matrixFrobeniusSq (varianceProfileMatrix S 0 x) ∂originalFlatEntryMeasure laws) =
      ∑ i, ∑ j, S i j := by
  unfold EllipticLaw.matrixFrobeniusSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => original_profile_noise_entry_square_integrable laws S i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => original_profile_noise_entry_square_integrable laws S i j)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [varianceProfileMatrix, Matrix.zero_apply, add_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hS i j)]
  rw [integral_const_mul, original_flat_coordinate_square_mean, mul_one]

theorem original_regularized_log_square_integrable [Nonempty ι]
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => EllipticLaw.regularizedLogDet (varianceProfileMatrix S D x) η ^ 2)
      (originalFlatEntryMeasure laws) :=
  regularizedLogDet_square_integrable _ _ (varianceProfileMatrix_measurable S D)
    (original_profile_energy_integrable laws S D) hη

end PeriodicBands
