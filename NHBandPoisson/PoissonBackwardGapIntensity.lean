module

public import NHBandPoisson.PoissonBackwardGapProcess
public import NHBandPoisson.StationaryTimeMarkMeasure

/-! The predecessor gap at a typical switch is defined by the
normalized stationary gap intensity. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonBackwardGapIntensity : Measure ℝ≥0∞ :=
  unitIntervalMarkIntensity expectedPoissonLineBackwardGapMeasure

theorem poissonBackwardGapIntensity_univ :
    poissonBackwardGapIntensity univ = ENNReal.ofReal (4/Real.pi) :=
  unitIntervalMarkIntensity_univ _ map_fst_expectedPoissonLineBackwardGapMeasure

instance : IsFiniteMeasure poissonBackwardGapIntensity :=
  ⟨poissonBackwardGapIntensity_univ.trans_lt ENNReal.ofReal_lt_top⟩

theorem expectedPoissonLineBackwardGapMeasure_prod :
    expectedPoissonLineBackwardGapMeasure = (volume : Measure ℝ).prod poissonBackwardGapIntensity :=
  measure_eq_volume_prod_unitIntervalMarkIntensity _ ENNReal.ofReal_ne_top
    map_fst_expectedPoissonLineBackwardGapMeasure map_expectedPoissonLineBackwardGapMeasure_translate

def poissonBackwardGapLaw : Measure ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi/4) • poissonBackwardGapIntensity

instance : IsProbabilityMeasure poissonBackwardGapLaw := by
  constructor
  rw [poissonBackwardGapLaw,Measure.smul_apply,smul_eq_mul,poissonBackwardGapIntensity_univ,
    ← ENNReal.ofReal_mul (by positivity),show (Real.pi/4)*(4/Real.pi) = 1 by field_simp [Real.pi_ne_zero],
    ENNReal.ofReal_one]

theorem poissonBackwardGapIntensity_eq_smul_law :
    poissonBackwardGapIntensity = ENNReal.ofReal (4/Real.pi) • poissonBackwardGapLaw := by
  rw [poissonBackwardGapLaw,smul_smul,← ENNReal.ofReal_mul (by positivity),
    show (4/Real.pi)*(Real.pi/4) = 1 by field_simp [Real.pi_ne_zero],ENNReal.ofReal_one,one_smul]

theorem expectedPoissonLineBackwardGapMeasure_apply {B : Set (ℝ × ℝ≥0∞)} (hB : MeasurableSet B) :
    expectedPoissonLineBackwardGapMeasure B =
      ∫⁻ p, lineBackwardGapMeasure (poissonLineSwitchObservation p) B ∂law :=
  Measure.bind_apply hB (measurable_lineBackwardGapMeasure.comp measurable_poissonLineSwitchObservation).aemeasurable

end NHBandPoisson.PlanarPoissonSample
