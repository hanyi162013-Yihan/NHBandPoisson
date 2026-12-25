module

public import NHBandPoisson.PoissonMarkedIntervalCounts

/-! The empirical observation records the fraction of the segment
at which each ordered displacement pair is seen. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def unitTimeSwitchMark (r : ℝ) (p : SegmentSwitchMark) : SegmentSwitchMark :=
  (p.1/r,p.2)

theorem continuous_unitTimeSwitchMark (r : ℝ) : Continuous (unitTimeSwitchMark r) :=
  (continuous_fst.div_const r).prodMk continuous_snd

def poissonCenteredSpaceTimeEmpiricalMeasure (r : ℝ) (p : State) : FiniteMeasure SegmentSwitchMark :=
  (1/r:ℝ).toNNReal • ((finiteOrZeroMeasure
    ((poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r))).map (unitTimeSwitchMark r))

def centeredSwitchSpaceTimeIntensity : FiniteMeasure SegmentSwitchMark :=
  ⟨openUnitUniform.prod poissonCenteredSwitchMarkIntensity,inferInstance⟩

theorem poissonCenteredSpaceTimeEmpiricalMeasure_mass (r : ℝ) (p : State) :
    (poissonCenteredSpaceTimeEmpiricalMeasure r p).mass = (poissonCenteredMarkEmpiricalMeasure r p).mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  simp only [poissonCenteredSpaceTimeEmpiricalMeasure,poissonCenteredMarkEmpiricalMeasure,
    FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,Measure.smul_apply,
    Measure.map_apply (continuous_unitTimeSwitchMark r).measurable MeasurableSet.univ,
    Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]

theorem centeredSwitchSpaceTimeIntensity_mass :
    centeredSwitchSpaceTimeIntensity.mass = poissonCenteredSwitchMarkIntensityFinite.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  change (openUnitUniform.prod poissonCenteredSwitchMarkIntensity) univ = poissonCenteredSwitchMarkIntensity univ
  rw [← univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]

theorem centeredSwitchSpaceTimeIntensity_nonzero : centeredSwitchSpaceTimeIntensity ≠ 0 := by
  apply centeredSwitchSpaceTimeIntensity.mass_nonzero_iff.mp
  rw [centeredSwitchSpaceTimeIntensity_mass]
  exact poissonCenteredSwitchMarkIntensityFinite.mass_nonzero_iff.mpr
    poissonCenteredSwitchMarkIntensityFinite_nonzero

theorem poissonCenteredSpaceTimeEmpiricalMeasure_real_Ioo {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    (poissonCenteredSpaceTimeEmpiricalMeasure r p : Measure SegmentSwitchMark).real (Ioo a b ×ˢ K) =
      (poissonCenteredMarkCount (Ioo ((max 0 a)*r) ((min 1 b)*r)) K p).toReal/r := by
  let M := (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r)
  have hM : ((centeredSegmentSwitchObservation (radialSpectralPoint p) r).finiteMeasure :
      Measure SegmentSwitchMark) = M := centeredSegmentSwitchObservation_measure_eq_restrict hP r
  have : IsFiniteMeasure M := hM ▸ inferInstance
  have hf : Measurable (unitTimeSwitchMark r) := (continuous_unitTimeSwitchMark r).measurable
  have hSet : (unitTimeSwitchMark r) ⁻¹' (Ioo a b ×ˢ K) ∩ Prod.fst ⁻¹' Ioo 0 r =
      Ioo ((max 0 a)*r) ((min 1 b)*r) ×ˢ K := by
    ext q
    change ((a < q.1/r ∧ q.1/r < b) ∧ q.2 ∈ K) ∧ (0 < q.1 ∧ q.1 < r) ↔
      ((max 0 a)*r < q.1 ∧ q.1 < (min 1 b)*r) ∧ q.2 ∈ K
    have h0 : 0 < q.1/r ↔ 0 < q.1 := by rw [lt_div_iff₀ hr,zero_mul]
    have h1 : q.1/r < 1 ↔ q.1 < r := div_lt_one hr
    rw [← lt_div_iff₀ hr,← div_lt_iff₀ hr,max_lt_iff,lt_min_iff,h0,h1]
    tauto
  change ((1/r:ℝ).toNNReal • ((finiteOrZeroMeasure M).map (unitTimeSwitchMark r)) :
    FiniteMeasure SegmentSwitchMark).toMeasure.real (Ioo a b ×ˢ K) = _
  rw [FiniteMeasure.toMeasure_smul,measureReal_def,Measure.smul_apply,FiniteMeasure.toMeasure_map,
    finiteOrZeroMeasure_coe,Measure.map_apply hf (measurableSet_Ioo.prod hK),
    show M = (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r) from rfl,
    Measure.restrict_apply (hf (measurableSet_Ioo.prod hK)),hSet,← poissonCenteredMarkCount]
  change ((ENNReal.ofReal (1/r))*(poissonCenteredMarkCount (Ioo ((max 0 a)*r) ((min 1 b)*r)) K p)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),one_div,mul_comm,← div_eq_mul_inv]

theorem tendsto_poissonCenteredSpaceTimeEmpiricalMeasure_real_Ioo {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop)
    (hSimple : (poissonCenteredLineSwitchMeasure p).map Prod.fst =
      Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)))
    {K : Set (ℂ × ℂ)} (hK : MeasurableSet K)
    (hRate : Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r) atTop
      (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal))
    (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ (poissonCenteredSpaceTimeEmpiricalMeasure r p : Measure SegmentSwitchMark).real
      (Ioo a b ×ˢ K)) atTop (𝓝 ((centeredSwitchSpaceTimeIntensity : Measure SegmentSwitchMark).real
      (Ioo a b ×ˢ K))) := by
  let l := max (0:ℝ) a
  let u := min (1:ℝ) b
  have hMass : (centeredSwitchSpaceTimeIntensity : Measure SegmentSwitchMark).real (Ioo a b ×ˢ K) =
      (ENNReal.ofReal (u-l)).toReal*(poissonCenteredSwitchMarkIntensity K).toReal := by
    change (openUnitUniform.prod poissonCenteredSwitchMarkIntensity).real (Ioo a b ×ˢ K) = _
    rw [measureReal_def,Measure.prod_prod,openUnitUniform,Measure.restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioo,sup_comm a 0,inf_comm b 1,Real.volume_Ioo,ENNReal.toReal_mul]
  rw [hMass]
  by_cases h : l < u
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)]
    refine (tendsto_poissonCenteredMarkRate_interval hK hP hSimple hRate (le_max_left _ _) h.le).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (poissonCenteredSpaceTimeEmpiricalMeasure_real_Ioo hP hr a b hK).symm
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),ENNReal.toReal_zero,zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [poissonCenteredSpaceTimeEmpiricalMeasure_real_Ioo hP hr a b hK]
    have he : Ioo (l*r) (u*r) = ∅ := Ioo_eq_empty (mul_le_mul_of_nonneg_right (le_of_not_gt h) hr.le).not_gt
    change 0 = (poissonCenteredMarkCount (Ioo (l*r) (u*r)) K p).toReal/r
    simp only [he,poissonCenteredMarkCount,empty_prod,measure_empty,ENNReal.toReal_zero,zero_div]

end NHBandPoisson.PlanarPoissonSample
