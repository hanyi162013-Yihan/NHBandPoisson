module

public import PeriodicBands.ComplexProfileAreaIntegrability
public import PeriodicBands.OriginalCircularLocalDistance
public import PeriodicBands.ProfileDimensionGrowth
public import EllipticLaw.Section4.MeanPotentialDistance
public import EllipticLaw.Appendix.BoundedLipschitzWeakConvergence
public import EllipticLaw.Section4.CircularPressureTarget

/-! # Actual complex empirical spectral local distances and their integrability -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_circular_area_error_joint_integrable
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → CenteredUnitLaw) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ =>
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 y.1) y.2)
      ((complexFlatEntryMeasure laws).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))) := by
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by
    simp only [P.row_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul, le_refl]
  have hLog := complex_profile_normalized_log_area_integrable (P.positive n) laws (P.S n)
    (P.nonneg n) hTotal (Metric.closedBall (0 : ℂ) R)
    (isCompact_closedBall (0 : ℂ) R).measure_ne_top
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop))
  have hCirc : IntegrableOn (horizontalEllipticPotential 0) (Metric.closedBall (0 : ℂ) R) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      (horizontalEllipticPotential_continuous (by norm_num) (by norm_num)).continuousOn
  exact (hLog.sub (hCirc.comp_snd (complexFlatEntryMeasure laws))).abs

theorem complex_circular_local_distance_integrable
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → CenteredUnitLaw) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x => localPotentialDistance (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) R) (complexFlatEntryMeasure laws) := by
  simp_rw [matrix_circular_local_distance_eq]
  exact (complex_circular_area_error_joint_integrable P n laws hR).integral_prod_left

theorem complex_circular_local_distance_mean_eq
    (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → CenteredUnitLaw) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, localPotentialDistance (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) R ∂complexFlatEntryMeasure laws) =
    (∫ y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 y.1) y.2
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict (Metric.closedBall (0 : ℂ) R))) := by
  simp_rw [matrix_circular_local_distance_eq]
  exact (integral_prod _ (complex_circular_area_error_joint_integrable P n laws hR)).symm

theorem complex_empirical_boundedLipschitz_integrable {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ) :
    Integrable (fun x => boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix S 0 x))
      (diskProbabilityMeasure 1)) (complexFlatEntryMeasure laws) := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI := diskProbabilityMeasure_probability zero_lt_one
  have hm : Measurable (fun x => boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix S 0 x))
      (diskProbabilityMeasure 1)) :=
    (measurable_boundedLipschitzDist_empirical circularProbabilityMeasure).comp (complexVarianceProfileMatrix_measurable S 0)
  exact (integrable_const (2 : ℝ)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ (fun x => boundedLipschitzDist_nonneg _ _))
    (ae_of_all _ (fun x => boundedLipschitzDist_le_two _ _))

end PeriodicBands
