module

public import NHBandPoisson.PoissonFractionMarkWindow
public import NHBandPoisson.ConditionalSingletonKernel
public import NHBandPoisson.PoissonSegmentSwitchSmallLength
public import NHBandPoisson.PoissonLineSwitchDependence

/-! Condition on the presence of exactly one geometric switch.
Its position and displacement mark converge in total variation to
the uniform fraction and the independent stationary mark law. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonUniqueSwitchEvent (r : ℝ) : Set State :=
  {p | poissonFractionMarkWindow r p univ = 1}

theorem measurableSet_poissonUniqueSwitchEvent (r : ℝ) :
    MeasurableSet (poissonUniqueSwitchEvent r) :=
  (measurableSet_singleton (1:ℝ≥0∞)).preimage
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_poissonFractionMarkWindow r))

theorem ae_poissonFractionMarkWindow_mass_eq (r : ℝ) :
    ∀ᵐ p ∂law, poissonFractionMarkWindow r p univ = poissonLineSwitchCount (Ioo 0 r) p := by
  filter_upwards [ae_map_fst_poissonCenteredLineSwitchMeasure] with p hp
  rw [poissonFractionMarkWindow,Measure.map_apply (continuous_unitTimeSwitchMark r).measurable
    MeasurableSet.univ,preimage_univ,poissonLocalCenteredSwitchMeasure,zero_add,
    Measure.restrict_apply_univ,← Measure.map_apply measurable_fst measurableSet_Ioo,hp]
  rfl

theorem real_poissonUniqueSwitchEvent_eq {r : ℝ} (hr : 0 < r) :
    law.real (poissonUniqueSwitchEvent r) =
      law.real {p | segmentNearestSwitchInteger 0 (r:ℂ) p = 1} := by
  simp only [measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_poissonFractionMarkWindow_mass_eq r,
    ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hr] with p hM hC
  change (poissonFractionMarkWindow r p univ = 1) = (segmentNearestSwitchInteger 0 (r:ℂ) p = 1)
  rw [hM,hC]
  simp

theorem tendsto_real_poissonUniqueSwitchEvent_div :
    Tendsto (fun r : ℝ ↦ law.real (poissonUniqueSwitchEvent r)/r)
      (𝓝[>] (0:ℝ)) (𝓝 (4/Real.pi)) := by
  apply tendsto_real_segmentNearestSwitchInteger_one_div.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0)] with r hr
  rw [real_poissonUniqueSwitchEvent_eq hr]

def conditionalUniqueSwitchFractionMarkLaw (r : ℝ) : Measure SegmentSwitchMark :=
  (cond law (poissonUniqueSwitchEvent r)).bind (poissonFractionMarkWindow r)

theorem eventually_poissonUniqueSwitchEvent_ne_zero :
    ∀ᶠ r in 𝓝[>] (0:ℝ), law (poissonUniqueSwitchEvent r) ≠ 0 := by
  filter_upwards [tendsto_real_poissonUniqueSwitchEvent_div (Ioi_mem_nhds (by positivity : 0 < 4/Real.pi))]
    with r hRate
  intro h
  have hPos : 0 < law.real (poissonUniqueSwitchEvent r)/r := hRate
  rw [measureReal_def,h,ENNReal.toReal_zero,zero_div] at hPos
  exact hPos.false

theorem conditionalUniqueSwitchFractionMarkLaw_isProbability {r : ℝ}
    (h : law (poissonUniqueSwitchEvent r) ≠ 0) :
    IsProbabilityMeasure (conditionalUniqueSwitchFractionMarkLaw r) :=
  bind_cond_isProbabilityMeasure_of_mass_one law (measurableSet_poissonUniqueSwitchEvent r) h
    (measurable_poissonFractionMarkWindow r) (fun _ hp ↦ hp)

theorem abs_real_conditionalUniqueSwitchFractionMarkLaw_sub_le {r : ℝ} (hr : 0 < r)
    (h : law (poissonUniqueSwitchEvent r) ≠ 0) {B : Set SegmentSwitchMark} (hB : MeasurableSet B) :
    |(conditionalUniqueSwitchFractionMarkLaw r).real B -
      (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).real B| ≤
    1-(law.real (poissonUniqueSwitchEvent r)/r)/(4/Real.pi) := by
  rw [div_div]
  exact abs_real_cond_bind_sub_le_of_mass_one law (measurableSet_poissonUniqueSwitchEvent r) h
    (measurable_poissonFractionMarkWindow r) (fun _ hp ↦ hp) (by positivity)
    (law_bind_poissonFractionMarkWindow hr) hB

theorem tendstoUniformly_conditionalUniqueSwitchFractionMarkLaw :
    TendstoUniformly
      (fun r (B : {B : Set SegmentSwitchMark // MeasurableSet B}) ↦
        (conditionalUniqueSwitchFractionMarkLaw r).real B.1)
      (fun B ↦ (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).real B.1)
      (𝓝[>] (0:ℝ)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hK : (4/Real.pi : ℝ) ≠ 0 := by positivity
  have hBound := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_real_poissonUniqueSwitchEvent_div.div_const (4/Real.pi))
  rw [div_self hK,sub_self] at hBound
  filter_upwards [hBound (Iio_mem_nhds hε),eventually_poissonUniqueSwitchEvent_ne_zero,
    (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0)] with r hεr hE hr B
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_real_conditionalUniqueSwitchFractionMarkLaw_sub_le hr hE B.2).trans_lt hεr

end NHBandPoisson.PlanarPoissonSample
