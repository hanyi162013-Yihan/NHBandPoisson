module

public import NHBandPoisson.PoissonBackwardGapProbe

/-! The decrease in stationary void probability equals the
integrated typical-switch gap survival over the enlarged interval. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem real_law_switchAfterVoidEvent {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    law.real (switchAfterVoidEvent s h) =
      nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h) := by
  let A := {p | poissonLineSwitchCount (Ioo (-s) 0) p = 0}
  let B := {p | poissonLineSwitchCount (Ioo 0 h) p = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_poissonLineSwitchCount measurableSet_Ioo) measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun (measurable_poissonLineSwitchCount measurableSet_Ioo) measurable_const
  have hSplit : switchAfterVoidEvent s h = A \ (A ∩ B) := by
    ext p
    change (p ∈ A ∧ p ∉ B) ↔ p ∈ A ∧ ¬(p ∈ A ∧ p ∈ B)
    tauto
  have hSA : law.real A = nearestAtomDistanceProbability s := by
    simpa only [zero_sub,neg_neg] using real_law_poissonLineSwitchCount_Ioo_zero (a := -s) (b := 0) (neg_nonpos.mpr hs)
  have hJoint : A ∩ B =
      {p | ENNReal.ofReal s ≤ backwardSwitchWait 0 p ∧ ENNReal.ofReal h ≤ forwardSwitchWait 0 p} := by
    ext p
    change (poissonLineSwitchCount (Ioo (-s) 0) p = 0 ∧ poissonLineSwitchCount (Ioo 0 h) p = 0) ↔
      (ENNReal.ofReal s ≤ backwardSwitchWait 0 p ∧ ENNReal.ofReal h ≤ forwardSwitchWait 0 p)
    rw [← not_lt,backwardSwitchWait_lt_ofReal_iff,← not_lt,forwardSwitchWait_lt_ofReal_iff,
      not_not,not_not,zero_sub,zero_add]
  rw [hSplit,measureReal_sdiff inter_subset_left (hA.inter hB),hSA,hJoint,
    real_law_backward_forwardSwitchWait_survival 0 hs hh]

theorem expectedPoissonLineBackwardGapMeasure_probe_lintegral (s h : ℝ) :
    expectedPoissonLineBackwardGapMeasure (backwardGapProbeRegion s h) =
      ∫⁻ t in Ioo 0 h, poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t))) := by
  rw [expectedPoissonLineBackwardGapMeasure_prod,Measure.prod_apply (measurableSet_backwardGapProbeRegion s h)]
  let F (t : ℝ) := poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t)))
  have hF : (fun t ↦ poissonBackwardGapIntensity (Prod.mk t ⁻¹' backwardGapProbeRegion s h)) =
      (Ioo 0 h).indicator F := by
    funext t
    by_cases ht : t ∈ Ioo 0 h
    · rw [indicator_of_mem ht]
      have hSlice : Prod.mk t ⁻¹' backwardGapProbeRegion s h = Ici (ENNReal.ofReal (s+t)) := by
        ext g
        change (t ∈ Ioo 0 h ∧ ENNReal.ofReal (s+t) ≤ g) ↔ ENNReal.ofReal (s+t) ≤ g
        simp only [ht,true_and]
      rw [hSlice]
    · rw [indicator_of_notMem ht]
      have hSlice : Prod.mk t ⁻¹' backwardGapProbeRegion s h = ∅ := by
        ext g
        change (t ∈ Ioo 0 h ∧ ENNReal.ofReal (s+t) ≤ g) ↔ False
        simp only [ht,false_and]
      rw [hSlice,measure_empty]
  rw [hF,lintegral_indicator measurableSet_Ioo]

theorem measurable_poissonBackwardGapIntensity_survival (s : ℝ) :
    Measurable (fun t : ℝ ↦ poissonBackwardGapIntensity (Ici (ENNReal.ofReal (s+t)))) := by
  refine Antitone.measurable ?_
  intro x y hxy
  exact measure_mono (Ici_subset_Ici.mpr (ENNReal.ofReal_le_ofReal (add_le_add_right hxy s)))

theorem void_sub_void_eq_integral_backwardGapIntensity {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h) =
      ∫ t in Ioo 0 h, poissonBackwardGapIntensity.real (Ici (ENNReal.ofReal (s+t))) := by
  rw [← real_law_switchAfterVoidEvent hs hh,measureReal_def,
    ← expectedPoissonLineBackwardGapMeasure_probe_eq hs,expectedPoissonLineBackwardGapMeasure_probe_lintegral]
  exact (integral_toReal (measurable_poissonBackwardGapIntensity_survival s).aemeasurable
    (ae_of_all _ fun t ↦ measure_lt_top _ _)).symm

theorem void_sub_void_eq_integral_backwardGapLaw {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+h) =
      (4/Real.pi) * ∫ t in Ioo 0 h, poissonBackwardGapLaw.real (Ici (ENNReal.ofReal (s+t))) := by
  rw [void_sub_void_eq_integral_backwardGapIntensity hs hh,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change poissonBackwardGapIntensity.real (Ici (ENNReal.ofReal (s+t))) =
    (4/Real.pi)*poissonBackwardGapLaw.real (Ici (ENNReal.ofReal (s+t)))
  rw [poissonBackwardGapIntensity_eq_smul_law,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity)]

end NHBandPoisson.PlanarPoissonSample
