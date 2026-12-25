module

public import NHBandPoisson.PoissonLineSwitchProcess
public import NHBandPoisson.PoissonSwitchIntensity

/-! The stationary switch process on the real line has intensity
`4 / π` times Lebesgue measure. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def expectedPoissonLineSwitchMeasure : Measure ℝ :=
  law.bind (fun p ↦ (poissonLineSwitchObservation p).measure)

theorem expectedPoissonLineSwitchMeasure_apply {B : Set ℝ} (hB : MeasurableSet B) :
    expectedPoissonLineSwitchMeasure B = ∫⁻ p, (poissonLineSwitchObservation p).measure B ∂law :=
  Measure.bind_apply hB
    (LocallyFiniteBorelObservation.measurable_measure.comp measurable_poissonLineSwitchObservation).aemeasurable

theorem ae_poissonLineSwitchObservation_measure_eq_count_ncard {B : Set ℝ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∀ᵐ p ∂law, (poissonLineSwitchObservation p).measure B =
      ((nearestTieTimes (radialSpectralPoint p) ∩ B).ncard : ℝ≥0∞) := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count] with p hp
  let M := (poissonLineSwitchObservation p).measure
  let K := nearestTieTimes (radialSpectralPoint p)
  have hLt : M B < ∞ :=
    (measure_mono subset_closure).trans_lt (Metric.isCompact_of_isClosed_isBounded isClosed_closure hBb.closure).measure_lt_top
  have he : M B = Measure.count (B ∩ K) := by
    change (poissonLineSwitchObservation p).measure B = _
    rw [hp,Measure.restrict_apply hB]
  have hf : (B ∩ K).Finite := Measure.count_apply_lt_top.mp (he ▸ hLt)
  calc
    M B = Measure.count (B ∩ K) := he
    _ = ((B ∩ K).ncard : ℝ≥0∞) := by
      rw [Measure.count_apply hf.measurableSet,← hf.cast_ncard_eq]
      simp
    _ = ((K ∩ B).ncard : ℝ≥0∞) := by rw [inter_comm]

theorem expectedPoissonLineSwitchMeasure_Ioo (a b : ℝ) :
    expectedPoissonLineSwitchMeasure (Ioo a b) = ENNReal.ofReal ((4/Real.pi)*(b-a)) := by
  rw [expectedPoissonLineSwitchMeasure_apply measurableSet_Ioo,
    lintegral_congr_ae (ae_poissonLineSwitchObservation_measure_eq_count_ncard measurableSet_Ioo
      (Metric.isBounded_Ioo a b)),
    lintegral_ncard_nearestTieTimes_realInterval]

theorem expectedPoissonLineSwitchMeasure_singleton (a : ℝ) : expectedPoissonLineSwitchMeasure {a} = 0 := by
  rw [expectedPoissonLineSwitchMeasure_apply (measurableSet_singleton a)]
  calc
    (∫⁻ p, (poissonLineSwitchObservation p).measure {a} ∂law) = ∫⁻ _ : State, 0 ∂law := by
      apply lintegral_congr_ae
      filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count_ncard (measurableSet_singleton a)
        (Set.finite_singleton a).isBounded,ae_distinct_radialSpectralPoint_distances (a : ℂ)] with p hp hD
      have he : nearestTieTimes (radialSpectralPoint p) ∩ {a} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro t ⟨⟨i,j,hij,_,hTie⟩,rfl⟩
        exact hij (hD hTie)
      rw [hp,he,ncard_empty,Nat.cast_zero]
    _ = 0 := lintegral_zero

theorem expectedPoissonLineSwitchMeasure_eq :
    expectedPoissonLineSwitchMeasure = ENNReal.ofReal (4/Real.pi) • volume := by
  let M : Measure ℝ := ENNReal.ofReal (4/Real.pi) • volume
  show expectedPoissonLineSwitchMeasure = M
  symm
  apply Measure.ext_of_Ioc' _ _
  · intro a b _
    change ENNReal.ofReal (4/Real.pi) * volume (Ioc a b) ≠ ∞
    rw [Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro a b hab
    have hSingle : M {b} = 0 := by
      change ENNReal.ofReal (4/Real.pi) * volume {b} = 0
      rw [measure_singleton,mul_zero]
    rw [← Ioo_union_right hab,measure_union (by simp) (measurableSet_singleton b),
      measure_union (by simp) (measurableSet_singleton b),hSingle,expectedPoissonLineSwitchMeasure_singleton b,
      add_zero,add_zero,expectedPoissonLineSwitchMeasure_Ioo]
    change ENNReal.ofReal (4/Real.pi) * volume (Ioo a b) = _
    rw [Real.volume_Ioo,ENNReal.ofReal_mul (by positivity)]

end NHBandPoisson.PlanarPoissonSample
