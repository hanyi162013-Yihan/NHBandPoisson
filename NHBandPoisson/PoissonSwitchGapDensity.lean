module

public import NHBandPoisson.PoissonBisectorGapAbsoluteContinuity
public import NHBandPoisson.PoissonBackwardGapNoAtoms
public import NHBandPoisson.PoissonObservationCellLength
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The real gap intensity, the normalized typical-gap probability,
and the observation-cell length probability all have Lebesgue densities. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonBackwardGapRealIntensity : Measure ℝ :=
  poissonBackwardGapIntensity.map ENNReal.toReal

instance : IsFiniteMeasure poissonBackwardGapRealIntensity :=
  Measure.isFiniteMeasure_map poissonBackwardGapIntensity ENNReal.toReal

theorem poissonBackwardGapRealIntensity_absolutelyContinuous :
    poissonBackwardGapRealIntensity ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hNull
  let C := ENNReal.toReal ⁻¹' A
  have hC : MeasurableSet C := ENNReal.measurable_toReal hA
  rw [poissonBackwardGapRealIntensity,Measure.map_apply ENNReal.measurable_toReal hA,
    poissonBackwardGapIntensity,unitIntervalMarkIntensity_apply _ hC,
    expectedPoissonLineBackwardGapMeasure_apply (measurableSet_Ioo.prod hC)]
  have hAE : ∀ᵐ p ∂law, lineBackwardGapMeasure (poissonLineSwitchObservation p)
      (Ioo 0 1 ×ˢ C) = 0 := by
    filter_upwards [ae_backwardGapOfMeasure_has_predecessor,ae_nearestTieTimes_gap_notMem_null hA hNull,
      ae_poissonLineSwitchObservation_measure_eq_count] with p hP hPair hCount
    let M := poissonLineSwitchObservation p
    let K := nearestTieTimes (radialSpectralPoint p)
    let B := Ioo (0:ℝ) 1 ×ˢ C
    let F (t : ℝ) := (t,backwardGapOfMeasure M t)
    have hB : MeasurableSet B := measurableSet_Ioo.prod hC
    have hf : Measurable F := measurable_backwardGapPair M
    change M.measure.map F B = 0
    rw [Measure.map_apply hf hB,show M.measure = Measure.count.restrict K from hCount,
      Measure.restrict_apply (hf hB),Measure.count_eq_zero_iff]
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hK⟩
    obtain ⟨u,hu,hGap⟩ := hP t
    have hIn : (backwardGapOfMeasure M t).toReal ∈ A := ht.2
    rw [hGap,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1.1.le)] at hIn
    exact hPair u t hu.1.1 hu.1.2 hK hIn
  rw [lintegral_congr_ae hAE,lintegral_zero]

def poissonBackwardGapIntensityDensity : ℝ → ℝ≥0∞ :=
  poissonBackwardGapRealIntensity.rnDeriv volume

theorem measurable_poissonBackwardGapIntensityDensity : Measurable poissonBackwardGapIntensityDensity :=
  Measure.measurable_rnDeriv _ _

theorem poissonBackwardGapRealIntensity_eq_withDensity :
    poissonBackwardGapRealIntensity = volume.withDensity poissonBackwardGapIntensityDensity :=
  (Measure.withDensity_rnDeriv_eq _ _ poissonBackwardGapRealIntensity_absolutelyContinuous).symm

theorem map_poissonBackwardGapLaw_toReal_eq_withDensity :
    poissonBackwardGapLaw.map ENNReal.toReal =
      volume.withDensity (fun s ↦ ENNReal.ofReal (Real.pi/4)*poissonBackwardGapIntensityDensity s) := by
  rw [poissonBackwardGapLaw,Measure.map_smul _ ENNReal.measurable_toReal.aemeasurable]
  change _ • poissonBackwardGapRealIntensity = _
  rw [poissonBackwardGapRealIntensity_eq_withDensity]
  exact (withDensity_smul _ measurable_poissonBackwardGapIntensityDensity).symm

theorem map_poissonObservationCellLengthLaw_toReal :
    poissonObservationCellLengthLaw.map ENNReal.toReal =
      poissonBackwardGapRealIntensity.withDensity ENNReal.ofReal := by
  ext A hA
  let h := ENNReal.measurable_toReal
  let F := A.indicator ENNReal.ofReal
  have hF : Measurable F := ENNReal.measurable_ofReal.indicator hA
  rw [Measure.map_apply h hA,poissonObservationCellLengthLaw,withDensity_apply _ (h hA),
    withDensity_apply _ hA,← lintegral_indicator hA,poissonBackwardGapRealIntensity]
  change _ = ∫⁻ s, F s ∂poissonBackwardGapIntensity.map ENNReal.toReal
  rw [lintegral_map hF h,← lintegral_indicator (h hA)]
  apply lintegral_congr_ae
  filter_upwards [ae_poissonBackwardGapIntensity_pos_lt_top] with g hg
  by_cases hMem : g.toReal ∈ A
  · have hMem' : g ∈ ENNReal.toReal ⁻¹' A := hMem
    rw [indicator_of_mem hMem']
    change g = F g.toReal
    rw [show F g.toReal = ENNReal.ofReal g.toReal from indicator_of_mem hMem _,
      ENNReal.ofReal_toReal hg.2.ne]
  · have hMem' : g ∉ ENNReal.toReal ⁻¹' A := hMem
    rw [indicator_of_notMem hMem']
    exact (indicator_of_notMem hMem ENNReal.ofReal).symm

theorem map_poissonObservationCellLengthLaw_toReal_eq_withDensity :
    poissonObservationCellLengthLaw.map ENNReal.toReal =
      volume.withDensity (fun s ↦ ENNReal.ofReal s * poissonBackwardGapIntensityDensity s) := by
  rw [map_poissonObservationCellLengthLaw_toReal,poissonBackwardGapRealIntensity_eq_withDensity,
    ← withDensity_mul _ measurable_poissonBackwardGapIntensityDensity ENNReal.measurable_ofReal]
  congr 1
  funext s
  exact mul_comm _ _

end NHBandPoisson.PlanarPoissonSample
