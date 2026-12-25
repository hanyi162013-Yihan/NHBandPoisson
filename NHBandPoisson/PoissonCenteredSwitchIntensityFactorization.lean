module

public import NHBandPoisson.PoissonCenteredSwitchTimeMarginal
public import NHBandPoisson.StationaryTimeMarkMeasure

/-! The mean measure for centered switch marks factors into
Lebesgue time and a fixed finite measure on the ordered displacements. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem map_expectedPoissonCenteredLineSwitchMeasure_translate (a : ℝ) :
    expectedPoissonCenteredLineSwitchMeasure.map (translateCenteredSwitchMark a) =
      expectedPoissonCenteredLineSwitchMeasure := by
  ext B hB
  let f := translateCenteredSwitchMark a
  let F (M : Measure SegmentSwitchMark) := M.map f
  let g (M : Measure SegmentSwitchMark) := M B
  have hf : Measurable f := (continuous_translateCenteredSwitchMark a).measurable
  have hF : Measurable F := Measure.measurable_map _ hf
  have hg : Measurable g := Measure.measurable_coe hB
  rw [Measure.map_apply hf hB,expectedPoissonCenteredLineSwitchMeasure_apply (hf hB),
    expectedPoissonCenteredLineSwitchMeasure_apply hB]
  calc
    _ = ∫⁻ M, g M ∂(law.map poissonCenteredLineSwitchMeasure).map F := by
      rw [lintegral_map hg hF]
      change _ = ∫⁻ M, (g ∘ F) M ∂law.map poissonCenteredLineSwitchMeasure
      rw [lintegral_map (hg.comp hF) measurable_poissonCenteredLineSwitchMeasure]
      simp only [g,F,Function.comp_apply,Measure.map_apply hf hB]
    _ = _ := by
      rw [show (law.map poissonCenteredLineSwitchMeasure).map F = law.map poissonCenteredLineSwitchMeasure
        from map_law_translatePoissonCenteredLineSwitchMeasure a,
        lintegral_map hg measurable_poissonCenteredLineSwitchMeasure]

def poissonCenteredSwitchMarkIntensity : Measure (ℂ × ℂ) :=
  (expectedPoissonCenteredLineSwitchMeasure.restrict (Prod.fst ⁻¹' Ioo 0 1)).map Prod.snd

theorem poissonCenteredSwitchMarkIntensity_apply {B : Set (ℂ × ℂ)} (hB : MeasurableSet B) :
    poissonCenteredSwitchMarkIntensity B = expectedPoissonCenteredLineSwitchMeasure (Ioo 0 1 ×ˢ B) := by
  rw [poissonCenteredSwitchMarkIntensity,Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB),inter_comm,← Set.prod_eq]

theorem poissonCenteredSwitchMarkIntensity_univ :
    poissonCenteredSwitchMarkIntensity univ = ENNReal.ofReal (4/Real.pi) := by
  simp only [poissonCenteredSwitchMarkIntensity_apply MeasurableSet.univ,Set.prod_eq,preimage_univ,inter_univ]
  rw [← Measure.map_apply measurable_fst
    measurableSet_Ioo,map_fst_expectedPoissonCenteredLineSwitchMeasure,Measure.smul_apply,smul_eq_mul,
    Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]

instance : IsFiniteMeasure poissonCenteredSwitchMarkIntensity :=
  ⟨poissonCenteredSwitchMarkIntensity_univ.trans_lt ENNReal.ofReal_lt_top⟩

theorem expectedPoissonCenteredLineSwitchMeasure_prod :
    expectedPoissonCenteredLineSwitchMeasure = (volume : Measure ℝ).prod poissonCenteredSwitchMarkIntensity :=
  measure_eq_volume_prod_unitIntervalMarkIntensity _ ENNReal.ofReal_ne_top
    map_fst_expectedPoissonCenteredLineSwitchMeasure map_expectedPoissonCenteredLineSwitchMeasure_translate

end NHBandPoisson.PlanarPoissonSample
