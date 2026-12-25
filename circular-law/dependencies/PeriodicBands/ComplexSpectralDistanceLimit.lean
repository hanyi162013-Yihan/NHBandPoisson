module

public import PeriodicBands.ComplexCircularLocalDistance

/-! # Complex expected local potentials control the actual empirical weak distance

The probability spaces and dimensions may vary. Compactness of the circular
target and the proved potential-distance bound suffice; no separate random
spectral-tail assumption is required.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_mean_spectral_distance_of_local_potentials
    (P : IndependentProfileSequence)
    (laws : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → CenteredUnitLaw)
    (hLocal : ∀ R : ℝ, 0 ≤ R → Tendsto (fun n => ∫ x,
      (∫ z in Metric.closedBall (0 : ℂ) R, circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 x) z)
      ∂complexFlatEntryMeasure (laws n)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
      (diskProbabilityMeasure 1) ∂complexFlatEntryMeasure (laws n)) atTop (nhds 0) := by
  letI := diskProbabilityMeasure_probability zero_lt_one
  have hMean (R : ℝ) (hR : 0 ≤ R) : Tendsto (fun n => ∫ x,
      localPotentialDistance (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
        (diskProbabilityMeasure 1) R ∂complexFlatEntryMeasure (laws n)) atTop (nhds 0) := by
    simpa only [matrix_circular_local_distance_eq] using! hLocal R hR
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 48
  have hη : 0 < η := by dsimp only [η]; positivity
  have hLimit : Tendsto (fun n => (8 / (Real.pi * η ^ 2)) *
      ((∫ x, localPotentialDistance (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
          (diskProbabilityMeasure 1) (2 + η) ∂complexFlatEntryMeasure (laws n)) +
        ∫ x, localPotentialDistance (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
          (diskProbabilityMeasure 1) 2 ∂complexFlatEntryMeasure (laws n))) atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using!
      ((hMean (2 + η) (by positivity)).add (hMean 2 (by norm_num))).const_mul (8 / (Real.pi * η ^ 2))
  filter_upwards [(tendsto_order.mp hLimit).2 (ε / 2) (by positivity)] with n hn
  haveI := P.nonempty n
  have hν : ∀ᵐ z ∂diskProbabilityMeasure 1, ‖z‖ ≤ 1 := circularProbabilityMeasure_ae_norm_le
  have hBound := mean_boundedLipschitzDist_potential_bound (complexFlatEntryMeasure (laws n))
    (fun x => empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x)) (diskProbabilityMeasure 1)
    (fun x => empiricalEigenvalueMeasure_exists_ae_norm_bound _) hν
    (complex_empirical_boundedLipschitz_integrable (P.positive n) (laws n) (P.S n)) hη 1
    (complex_circular_local_distance_integrable P n (laws n) (by positivity : (0 : ℝ) ≤ 1 + 1 + η))
    (complex_circular_local_distance_integrable P n (laws n) (by norm_num : (0 : ℝ) ≤ 1 + 1))
  rw [cutoffDeficit_eq_zero_of_norm_bound (diskProbabilityMeasure 1) hν, mul_zero, add_zero] at hBound
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num] at hBound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun x => boundedLipschitzDist_nonneg _ _))]
  dsimp only [η] at hBound hn
  linarith

theorem complex_spectral_distance_probability_of_mean
    (P : IndependentProfileSequence)
    (laws : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → CenteredUnitLaw)
    (hMean : Tendsto (fun n => ∫ x,
      boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x)) (diskProbabilityMeasure 1)
      ∂complexFlatEntryMeasure (laws n)) atTop (nhds 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (complexFlatEntryMeasure (laws n)).real
      {x | t ≤ boundedLipschitzDist (empiricalEigenvalueMeasure (complexVarianceProfileMatrix (P.S n) 0 x))
        (diskProbabilityMeasure 1)}) atTop (nhds 0) := by
  letI := diskProbabilityMeasure_probability zero_lt_one
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa only [zero_div] using! hMean.div_const t)
  haveI := P.nonempty n
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => boundedLipschitzDist_nonneg _ _))
    (complex_empirical_boundedLipschitz_integrable (P.positive n) (laws n) (P.S n)) t
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using! h)

end PeriodicBands
