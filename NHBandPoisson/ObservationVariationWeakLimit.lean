module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Vanishing uniform event variation transfers weak limits. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_probabilityMeasure_of_tendsto_of_eventVariation {X : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : ℕ → ProbabilityMeasure X) (R : ProbabilityMeasure X) (hQ : Tendsto Q atTop (𝓝 R))
    (hV : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ B : Set X, MeasurableSet B →
      |(P n : Measure X).real B - (Q n : Measure X).real B| < ε) :
    Tendsto P atTop (𝓝 R) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro B hB
  have hP₀ : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ (P n : Measure X).real B) :=
    isCoboundedUnder_le_of_le atTop (fun _ ↦ measureReal_nonneg)
  have hP₁ : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (P n : Measure X).real B) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ ↦ measureReal_le_one)
  apply (limsup_le_iff hP₀ hP₁).mpr
  intro a ha
  let δ : ℝ := (a - (R : Measure X).real B) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hPos : 0 < (R : Measure X).real B + δ := hδ.trans_le (le_add_of_nonneg_left measureReal_nonneg)
  have hLimit := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hB
  have hLT : (R : Measure X) B < ENNReal.ofReal ((R : Measure X).real B + δ) := by
    rw [← ofReal_measureReal (measure_ne_top (R : Measure X) B)]
    exact (ENNReal.ofReal_lt_ofReal_iff hPos).mpr (lt_add_of_pos_right _ hδ)
  filter_upwards [eventually_lt_of_limsup_lt (hLimit.trans_lt hLT), hV δ hδ] with n hSmall hn
  have hQn := ((ENNReal.toReal_lt_toReal (measure_ne_top (Q n : Measure X) B) ENNReal.ofReal_ne_top).mpr
    hSmall).trans_eq (ENNReal.toReal_ofReal hPos.le)
  change (Q n : Measure X).real B < (R : Measure X).real B + δ at hQn
  have hDiff := (abs_lt.mp (hn B hB.measurableSet)).2
  dsimp only [δ] at hQn hDiff
  linarith

end NHBandPoisson
