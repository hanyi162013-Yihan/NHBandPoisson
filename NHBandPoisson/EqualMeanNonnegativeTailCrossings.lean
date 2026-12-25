module

public import NHBandPoisson.RealDensitySignedTailLaplace
public import NHBandPoisson.RealWassersteinOneSeparation

/-! Two distinct nonnegative laws with the same finite mean
have both signs of their upper-tail difference at positive thresholds. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem exists_positive_tail_crossings_of_equal_mean
    {P Q : ProbabilityMeasure ℝ} (hNe : P ≠ Q)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) (hQ : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x)
    (hIP : Integrable id (P : Measure ℝ)) (hIQ : Integrable id (Q : Measure ℝ))
    (hMean : (∫ x, x ∂(P : Measure ℝ)) = ∫ x, x ∂(Q : Measure ℝ)) :
    (∃ x > (0:ℝ), (Q : Measure ℝ).real (Ioi x) < (P : Measure ℝ).real (Ioi x)) ∧
      (∃ y > (0:ℝ), (P : Measure ℝ).real (Ioi y) < (Q : Measure ℝ).real (Ioi y)) := by
  let A (t : ℝ) := (P : Measure ℝ).real (Ioi t)
  let B (t : ℝ) := (Q : Measure ℝ).real (Ioi t)
  let F (t : ℝ) := A t-B t
  have hI : Integrable F := integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hP hQ hIP hIQ
  have hA := integrableOn_measureReal_Ioi_of_nonnegativeSupport _ hP hIP
  have hB := integrableOn_measureReal_Ioi_of_nonnegativeSupport _ hQ hIQ
  have hBelow (t : ℝ) (ht : t < 0) : F t = 0 := by
    simp only [F,A,B,measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hP ht,
      measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hQ ht,sub_self]
  have hMass : (∫ t, F t) = 0 := by
    have he : F =ᵐ[volume] (Ioi (0:ℝ)).indicator F := by
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
      by_cases h : 0 < t
      · exact (indicator_of_mem (show t ∈ Ioi (0:ℝ) from h) F).symm
      · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from h),hBelow t (lt_of_le_of_ne (le_of_not_gt h) ht)]
    rw [integral_congr_ae he,integral_indicator measurableSet_Ioi]
    have hPA : (∫ x, x ∂(P : Measure ℝ)) = ∫ t in Ioi (0:ℝ), A t := hIP.integral_eq_integral_meas_lt hP
    have hQB : (∫ x, x ∂(Q : Measure ℝ)) = ∫ t in Ioi (0:ℝ), B t := hIQ.integral_eq_integral_meas_lt hQ
    change (∫ t in Ioi (0:ℝ), A t-B t) = 0
    rw [integral_sub hA hB,← hPA,← hQB,hMean,sub_self]
  have hEq (h : (∫ t, |F t|) = 0) : False := by
    apply hNe ((realWassersteinOne_eq_zero_iff P Q).mp ?_)
    rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P Q hI,h,ENNReal.ofReal_zero]
  constructor
  · by_contra! h
    have hS : (fun t ↦ |F t|) =ᵐ[volume] fun t ↦ -(F t) := by
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
      by_cases h₀ : 0 < t
      · exact abs_of_nonpos (sub_nonpos.mpr (h t h₀))
      · simp only [hBelow t (lt_of_le_of_ne (le_of_not_gt h₀) ht),abs_zero,neg_zero]
    apply hEq
    rw [integral_congr_ae hS,integral_neg,hMass,neg_zero]
  · by_contra! h
    have hS : (fun t ↦ |F t|) =ᵐ[volume] F := by
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
      by_cases h₀ : 0 < t
      · exact abs_of_nonneg (sub_nonneg.mpr (h t h₀))
      · simp only [hBelow t (lt_of_le_of_ne (le_of_not_gt h₀) ht),abs_zero]
    exact hEq ((integral_congr_ae hS).trans hMass)

end NHBandPoisson
