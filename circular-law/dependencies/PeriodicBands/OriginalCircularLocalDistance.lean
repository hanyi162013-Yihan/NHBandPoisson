module

public import PeriodicBands.OriginalPotentialAreaError
public import PeriodicBands.ProfileDimensionGrowth
public import EllipticLaw.Section4.MeanPotentialDistance
public import EllipticLaw.Appendix.BoundedLipschitzWeakConvergence
public import EllipticLaw.Section4.CircularPressureTarget

/-! # Actual empirical spectral local distances and their original-law integrability -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem matrix_circular_local_distance_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (R : ℝ) :
    localPotentialDistance (empiricalEigenvalueMeasure A) (diskProbabilityMeasure 1) R =
      ∫ z in Metric.closedBall (0 : ℂ) R, circularPotentialErrorAt A z := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogDet_eq_empirical_potential A)] with z hz
  change abs ((∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure A) -
    (∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure 1)) = _
  rw [← hz, ← horizontal_circular_potential_eq z]
  rfl

theorem original_circular_area_error_joint_integrable
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → RealEntryLaw) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ =>
      circularPotentialErrorAt (varianceProfileMatrix (P.S n) 0 y.1) y.2)
      ((originalFlatEntryMeasure laws).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))) := by
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by rw [P.total_variance, one_mul]
  exact (original_circularPotentialError_area_bound (P.positive n) P laws (P.S n) (P.nonneg n) hTotal
    measurableSet_closedBall (isCompact_closedBall (0 : ℂ) R).measure_ne_top
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop)) hR (Set.Subset.refl _)
    (Real.exp_pos (-1)) (by norm_num : (0 : ℝ) < 1) le_rfl le_rfl).1

theorem original_circular_local_distance_integrable
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → RealEntryLaw) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x => localPotentialDistance (empiricalEigenvalueMeasure (varianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) R) (originalFlatEntryMeasure laws) := by
  simp_rw [matrix_circular_local_distance_eq]
  exact (original_circular_area_error_joint_integrable P n laws hR).integral_prod_left

theorem original_circular_local_distance_mean_eq
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → RealEntryLaw) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, localPotentialDistance (empiricalEigenvalueMeasure (varianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) R ∂originalFlatEntryMeasure laws) =
    (∫ y : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ,
      circularPotentialErrorAt (varianceProfileMatrix (P.S n) 0 y.1) y.2
      ∂(originalFlatEntryMeasure laws).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))) := by
  simp_rw [matrix_circular_local_distance_eq]
  exact (integral_prod _ (original_circular_area_error_joint_integrable P n laws hR)).symm

theorem original_empirical_boundedLipschitz_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ) :
    Integrable (fun x => boundedLipschitzDist (empiricalEigenvalueMeasure (varianceProfileMatrix S 0 x))
      (diskProbabilityMeasure 1)) (originalFlatEntryMeasure laws) := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI := diskProbabilityMeasure_probability zero_lt_one
  have hm : Measurable (fun x => boundedLipschitzDist (empiricalEigenvalueMeasure (varianceProfileMatrix S 0 x))
      (diskProbabilityMeasure 1)) :=
    (measurable_boundedLipschitzDist_empirical circularProbabilityMeasure).comp (varianceProfileMatrix_measurable S 0)
  exact (integrable_const (2 : ℝ)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ (fun x => boundedLipschitzDist_nonneg _ _))
    (ae_of_all _ (fun x => boundedLipschitzDist_le_two _ _))

end PeriodicBands
