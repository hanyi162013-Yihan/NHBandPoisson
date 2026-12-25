module

public import NHBandPoisson.PoissonLineSwitchIntensity
public import NHBandPoisson.PoissonAdjacentSwitchVoid
public import Mathlib.Probability.Independence.Basic

/-! Counts on adjacent long intervals in the stationary switch
process are dependent. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonLineSwitchCount (B : Set ℝ) (p : State) : ℝ≥0∞ :=
  (poissonLineSwitchObservation p).measure B

theorem measurable_poissonLineSwitchCount {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (poissonLineSwitchCount B) :=
  (Measure.measurable_coe hB).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp measurable_poissonLineSwitchObservation)

theorem ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger {a b : ℝ} (hab : a < b) :
    ∀ᵐ p ∂law, poissonLineSwitchCount (Ioo a b) p = (segmentNearestSwitchInteger (a : ℂ) (b : ℂ) p : ℝ≥0∞) := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count_ncard measurableSet_Ioo (Metric.isBounded_Ioo a b),
    ae_segmentNearestSwitchInteger_eq_ncard_nearestTieTimes_realInterval hab] with p hp he
  exact hp.trans (congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) he.symm)

theorem eventually_not_indepFun_adjacentPoissonLineSwitchCounts :
    ∀ᶠ r : ℝ in atTop,
      ¬ IndepFun (poissonLineSwitchCount (Ioo 0 r)) (poissonLineSwitchCount (Ioo r (2*r))) law := by
  filter_upwards [eventually_real_adjacentVoidEvent_lt_independent,eventually_gt_atTop (0:ℝ)] with r hLt hr
  intro hIndep
  let X := poissonLineSwitchCount (Ioo 0 r)
  let Y := poissonLineSwitchCount (Ioo r (2*r))
  have hX : ∀ᵐ p ∂law, X p = 0 ↔ segmentNearestSwitchInteger 0 (r : ℂ) p = 0 := by
    filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hr] with p hp
    change X p = (segmentNearestSwitchInteger 0 (r : ℂ) p : ℝ≥0∞) at hp
    rw [hp]
    simp
  have hY : ∀ᵐ p ∂law, Y p = 0 ↔ segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p = 0 := by
    filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger (show r < 2*r by linarith)] with p hp
    change Y p = (segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p : ℝ≥0∞) at hp
    rw [hp]
    simp
  have hP : law (X ⁻¹' {0}) = law {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 0} :=
    measure_congr (hX.mono fun _ hp ↦ eq_iff_iff.mpr hp)
  have hQ : law (Y ⁻¹' {0}) = law {p | segmentNearestSwitchInteger (r : ℂ) ((2*r : ℝ) : ℂ) p = 0} :=
    measure_congr (hY.mono fun _ hp ↦ eq_iff_iff.mpr hp)
  have hPQ : law (X ⁻¹' {0} ∩ Y ⁻¹' {0}) = law (adjacentVoidEvent r) :=
    measure_congr ((hX.and hY).mono fun _ hp ↦ eq_iff_iff.mpr (and_congr hp.1 hp.2))
  have h := hIndep.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton (0:ℝ≥0∞))
    (measurableSet_singleton (0:ℝ≥0∞))
  change law (X ⁻¹' {0} ∩ Y ⁻¹' {0}) = law (X ⁻¹' {0}) * law (Y ⁻¹' {0}) at h
  rw [hPQ,hP,hQ] at h
  have hEq := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hEq
  exact hLt.ne hEq

end NHBandPoisson.PlanarPoissonSample
