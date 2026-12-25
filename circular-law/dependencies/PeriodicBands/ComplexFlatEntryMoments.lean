module

public import PeriodicBands.ComplexVarianceProfileMatrix
public import PeriodicBands.RegularizedLogSquare
public import PeriodicBands.ComplexShiftedEnergy

/-! # Original independent finite-variance arrays have square-integrable regularized logs -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def complexFlatEntryMeasure (laws : ι × ι → CenteredUnitLaw) : Measure (ι × ι → ℂ) :=
  Measure.pi (fun p => (laws p).law)

instance complexFlatEntryMeasure_isProbabilityMeasure (laws : ι × ι → CenteredUnitLaw) :
    IsProbabilityMeasure (complexFlatEntryMeasure laws) := by unfold complexFlatEntryMeasure; infer_instance

theorem complex_flat_coordinate_square_integrable (laws : ι × ι → CenteredUnitLaw) (p : ι × ι) :
    Integrable (fun x => ‖x p‖ ^ 2) (complexFlatEntryMeasure laws) :=
  (measurePreserving_eval (fun p => (laws p).law) p).integrable_comp_of_integrable (complex_lindeberg_norm_square_integrable (laws p))

theorem complex_flat_coordinate_square_mean (laws : ι × ι → CenteredUnitLaw) (p : ι × ι) :
    (∫ x, ‖x p‖ ^ 2 ∂complexFlatEntryMeasure laws) = 1 := by
  have h := EllipticLaw.integral_comp_measurePreserving (measurePreserving_eval (fun p => (laws p).law) p)
    (g := fun x : ℂ => ‖x‖ ^ 2) ((measurable_norm.pow_const 2).aestronglyMeasurable)
  exact h.trans (laws p).variance

theorem complex_profile_noise_entry_square_integrable (laws : ι × ι → CenteredUnitLaw)
    (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x => ‖complexVarianceProfileMatrix S 0 x i j‖ ^ 2) (complexFlatEntryMeasure laws) := by
  simpa only [complexVarianceProfileMatrix, Matrix.zero_apply, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow] using
      (complex_flat_coordinate_square_integrable laws (i, j)).const_mul (Real.sqrt (S i j) ^ 2)

theorem complex_profile_entry_square_integrable (laws : ι × ι → CenteredUnitLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun x => ‖complexVarianceProfileMatrix S D x i j‖ ^ 2) (complexFlatEntryMeasure laws) := by
  have hBound : Integrable (fun x => 2 * ‖complexVarianceProfileMatrix S 0 x i j‖ ^ 2 + 2 * ‖D i j‖ ^ 2)
      (complexFlatEntryMeasure laws) :=
    ((complex_profile_noise_entry_square_integrable laws S i j).const_mul 2).add (integrable_const _)
  have hMeas : Measurable (fun x => ‖complexVarianceProfileMatrix S D x i j‖ ^ 2) := by
    unfold complexVarianceProfileMatrix
    fun_prop
  apply hBound.mono_nonneg hMeas.aestronglyMeasurable (ae_of_all _ (fun x => sq_nonneg _))
  apply ae_of_all
  intro x
  simpa only [complexVarianceProfileMatrix, Matrix.zero_apply, add_zero] using
    complex_norm_add_square_bound ((Real.sqrt (S i j) : ℂ) * x (i, j)) (D i j)

theorem complex_profile_energy_integrable (laws : ι × ι → CenteredUnitLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) :
    Integrable (fun x => EllipticLaw.matrixFrobeniusSq (complexVarianceProfileMatrix S D x))
      (complexFlatEntryMeasure laws) := by
  unfold EllipticLaw.matrixFrobeniusSq
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => complex_profile_entry_square_integrable laws S D i j))

theorem complex_profile_noise_energy_mean (laws : ι × ι → CenteredUnitLaw)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    (∫ x, EllipticLaw.matrixFrobeniusSq (complexVarianceProfileMatrix S 0 x) ∂complexFlatEntryMeasure laws) =
      ∑ i, ∑ j, S i j := by
  unfold EllipticLaw.matrixFrobeniusSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => complex_profile_noise_entry_square_integrable laws S i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => complex_profile_noise_entry_square_integrable laws S i j)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [complexVarianceProfileMatrix, Matrix.zero_apply, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hS i j)]
  rw [integral_const_mul, complex_flat_coordinate_square_mean, mul_one]

theorem complex_regularized_log_square_integrable [Nonempty ι]
    (laws : ι × ι → CenteredUnitLaw) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => EllipticLaw.regularizedLogDet (complexVarianceProfileMatrix S D x) η ^ 2)
      (complexFlatEntryMeasure laws) :=
  regularizedLogDet_square_integrable _ _ (complexVarianceProfileMatrix_measurable S D)
    (complex_profile_energy_integrable laws S D) hη

theorem complex_regularized_log_integrable [Nonempty ι]
    (laws : ι × ι → CenteredUnitLaw) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => EllipticLaw.regularizedLogDet (complexVarianceProfileMatrix S D x) η)
      (complexFlatEntryMeasure laws) := by
  have hSq := complex_regularized_log_square_integrable laws S D hη
  have hm := (EllipticLaw.contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
    (complexVarianceProfileMatrix_measurable S D)
  apply ((integrable_const (1 : ℝ)).add hSq).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  simp only [Function.comp_def, Pi.add_apply]
  nlinarith [sq_abs (EllipticLaw.regularizedLogDet (complexVarianceProfileMatrix S D x) η),
    sq_nonneg (|EllipticLaw.regularizedLogDet (complexVarianceProfileMatrix S D x) η| - 1)]

end PeriodicBands
