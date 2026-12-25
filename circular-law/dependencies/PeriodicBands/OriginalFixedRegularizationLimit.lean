module

public import PeriodicBands.UniformReferencePotential
public import PeriodicBands.ReferenceEntryComparison

/-! # C.12: actual original finite-family convergence at fixed regularization

The independent-reference limit, the proved finite-second-moment replacement
estimate and original concentration discharge every probabilistic input. Matrix
dimensions and prescribed original law patterns may vary arbitrarily.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem original_family_regularized_mean_convergence_C12
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∫ x, |regularizedLogDet
      (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z) x) η - circularRegularizedPotential z η|
      ∂originalFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) := by
  let refMean := fun n => ∫ x, regularizedLogDet
    (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z) x) η
    ∂originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)
  have hRef : Tendsto (fun n => |refMean n - circularRegularizedPotential z η|) atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using! ((uniform_reference_expected_potential_tendsto P z hη).sub_const
      (circularRegularizedPotential z η)).abs
  have hRate := (referenceEntryMeanRate_tendsto_zero laws uniformRealEntryLaw hη).comp P.vanishing
  have hSum : Tendsto (fun n => referenceEntryMeanRate laws uniformRealEntryLaw η (P.epsilon n) +
      |refMean n - circularRegularizedPotential z η|) atTop (nhds 0) := by
    simpa only [Function.comp_def, zero_add] using! hRate.add hRef
  apply squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) (fun n => ?_) hSum
  haveI := P.nonempty n
  have hInt := integrable_regularizedLogDet (originalFlatEntryMeasure (fun p => laws (tags n p)))
    (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z))
    (varianceProfileMatrix_measurable _ _) (original_profile_energy_integrable _ _ _) hη
  have hTriangle := integral_abs_sub_const_le_intermediate
    (originalFlatEntryMeasure (fun p => laws (tags n p))) hInt
    (circularRegularizedPotential z η) (refMean n)
  apply hTriangle.trans
  apply add_le_add _ (le_refl _)
  exact finite_family_row_stochastic_reference_mean_deviation laws uniformRealEntryLaw (tags n)
    (P.S n) (P.nonneg n) (P.row_sum n) (Matrix.scalar (Fin (P.size n)) z) hη (P.entry_le n)

theorem circularRegularizedV_neg (z : ℂ) {η : ℝ} (hη : 0 < η) :
    circularRegularizedV (-z) η = circularRegularizedV z η := by
  apply Eq.symm
  exact circularRegularizedV_unique (-z) hη (circularRegularizedV_pos z hη)
    (by simpa only [norm_neg] using! circularRegularizedV_equation z hη)

theorem circularRegularizedPotential_neg (z : ℂ) {η : ℝ} (hη : 0 < η) :
    circularRegularizedPotential (-z) η = circularRegularizedPotential z η := by
  simp only [circularRegularizedPotential, circularRegularizedV_neg z hη, norm_neg]

theorem varianceProfileMatrix_negative_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ℂ) (x : ι × ι → ℝ) :
    varianceProfileMatrix S (Matrix.scalar ι (-z)) x = varianceProfileMatrix S 0 x - Matrix.scalar ι z := by
  rw [varianceProfileMatrix_add_mean]
  have he : Matrix.scalar ι (-z) = -(Matrix.scalar ι z) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
  rw [he, sub_eq_add_neg]

theorem original_family_shifted_regularized_mean_convergence_C12
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∫ x, |regularizedLogDet
      (varianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z) η - circularRegularizedPotential z η|
      ∂originalFlatEntryMeasure (fun p => laws (tags n p))) atTop (nhds 0) := by
  simpa only [varianceProfileMatrix_negative_shift, circularRegularizedPotential_neg z hη] using!
    original_family_regularized_mean_convergence_C12 P laws tags (-z) hη

theorem original_family_shifted_regularized_probability_convergence_C12
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F) (z : ℂ)
    {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    Tendsto (fun n => (originalFlatEntryMeasure (fun p => laws (tags n p))).real
      {x | t ≤ |regularizedLogDet (varianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z) η -
        circularRegularizedPotential z η|}) atTop (nhds 0) := by
  have hMean := original_family_shifted_regularized_mean_convergence_C12 P laws tags z hη
  have hRate := hMean.div_const t
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa only [zero_div] using! hRate)
  haveI := P.nonempty n
  have hInt : Integrable (fun x => regularizedLogDet
      (varianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z) η)
      (originalFlatEntryMeasure (fun p => laws (tags n p))) := by
    simp_rw [← varianceProfileMatrix_negative_shift]
    exact integrable_regularizedLogDet _ _ (varianceProfileMatrix_measurable _ _)
      (original_profile_energy_integrable _ _ _) hη
  have hAbs : Integrable (fun x => |regularizedLogDet
      (varianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z) η - circularRegularizedPotential z η|)
      (originalFlatEntryMeasure (fun p => laws (tags n p))) := (hInt.sub (integrable_const _)).abs
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => abs_nonneg _)) hAbs t
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using! h)

end PeriodicBands
