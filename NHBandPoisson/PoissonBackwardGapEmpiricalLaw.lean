module

public import NHBandPoisson.PoissonBackwardGapStrongLaw
public import NHBandPoisson.WeakConvergenceBasisUnions
public import NHBandPoisson.MeasurableSegmentSwitchMeasure

/-! The empirical predecessor-gap measure on a growing segment
converges weakly to the gap intensity and normalizes to the typical-gap law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonBackwardGapEmpiricalMeasure (r : ℝ) (p : State) : FiniteMeasure ℝ≥0∞ :=
  (1/r:ℝ).toNNReal • ((finiteOrZeroMeasure
    ((lineBackwardGapMeasure (poissonLineSwitchObservation p)).restrict (Prod.fst ⁻¹' Ioo 0 r))).map Prod.snd)

def poissonBackwardGapIntensityFinite : FiniteMeasure ℝ≥0∞ :=
  ⟨poissonBackwardGapIntensity,inferInstance⟩

theorem poissonBackwardGapEmpiricalMeasure_real (p : State) {r : ℝ} (hr : 0 < r)
    {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    (poissonBackwardGapEmpiricalMeasure r p : Measure ℝ≥0∞).real K =
      (backwardGapMarkCount (Ioo 0 r) K p).toReal/r := by
  let M := poissonLineSwitchObservation p
  let Q := (lineBackwardGapMeasure M).restrict (Prod.fst ⁻¹' Ioo 0 r)
  have : IsFiniteMeasure Q := ⟨by
    change (lineBackwardGapMeasure M).restrict (Prod.fst ⁻¹' Ioo 0 r) univ < ∞
    rw [Measure.restrict_apply_univ,← Measure.map_apply measurable_fst measurableSet_Ioo,
      map_fst_lineBackwardGapMeasure]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)⟩
  change ((1/r:ℝ).toNNReal • ((finiteOrZeroMeasure Q).map Prod.snd) :
    FiniteMeasure ℝ≥0∞).toMeasure.real K = _
  rw [FiniteMeasure.toMeasure_smul,measureReal_def,Measure.smul_apply,FiniteMeasure.toMeasure_map,
    finiteOrZeroMeasure_coe,Measure.map_apply measurable_snd hK,
    show Q = (lineBackwardGapMeasure M).restrict (Prod.fst ⁻¹' Ioo 0 r) from rfl,
    Measure.restrict_apply (measurable_snd hK),inter_comm,← Set.prod_eq]
  change (ENNReal.ofReal (1/r)*(backwardGapMarkCount (Ioo 0 r) K p)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),one_div,mul_comm,← div_eq_mul_inv]

theorem poissonBackwardGapIntensityFinite_ne_zero : poissonBackwardGapIntensityFinite ≠ 0 := by
  apply poissonBackwardGapIntensityFinite.mass_nonzero_iff.mp
  intro h
  have hMass : poissonBackwardGapIntensity univ = 0 := by
    change (poissonBackwardGapIntensityFinite : Measure ℝ≥0∞) univ = 0
    rw [← FiniteMeasure.ennreal_mass,h,ENNReal.coe_zero]
  rw [poissonBackwardGapIntensity_univ] at hMass
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hMass

theorem toMeasure_poissonBackwardGapIntensityFinite_normalize :
    (poissonBackwardGapIntensityFinite.normalize : Measure ℝ≥0∞) = poissonBackwardGapLaw := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ poissonBackwardGapIntensityFinite_ne_zero]
  change ((poissonBackwardGapIntensityFinite.mass⁻¹ : ℝ≥0) : ℝ≥0∞) • poissonBackwardGapIntensity = _
  have hm := poissonBackwardGapIntensityFinite.mass_nonzero_iff.mpr poissonBackwardGapIntensityFinite_ne_zero
  rw [ENNReal.coe_inv hm,FiniteMeasure.ennreal_mass,
    show (poissonBackwardGapIntensityFinite : Measure ℝ≥0∞) = poissonBackwardGapIntensity from rfl,
    poissonBackwardGapIntensity_univ,← ENNReal.ofReal_inv_of_pos (by positivity),poissonBackwardGapLaw]
  congr 2
  field_simp [Real.pi_ne_zero]

theorem ae_tendsto_poissonBackwardGapEmpiricalMeasure :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonBackwardGapEmpiricalMeasure r p) atTop
      (𝓝 poissonBackwardGapIntensityFinite) := by
  let B := countableBasisUnion ℝ≥0∞
  have hB U : MeasurableSet (B U) := (isOpen_countableBasisUnion U).measurableSet
  filter_upwards [ae_tendsto_backwardGapMarkRate_family B hB,
    ae_tendsto_backwardGapMarkRate (K := univ) MeasurableSet.univ] with p hEach hMass
  have hRate {K : Set ℝ≥0∞} (hK : MeasurableSet K)
      (h : Tendsto (fun r : ℝ ↦ (backwardGapMarkCount (Ioo 0 r) K p).toReal/r) atTop
        (𝓝 (poissonBackwardGapIntensity.real K))) :
      Tendsto (fun r : ℝ ↦ poissonBackwardGapEmpiricalMeasure r p K) atTop
        (𝓝 (poissonBackwardGapIntensityFinite K)) := by
    apply NNReal.tendsto_coe.mp
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (poissonBackwardGapEmpiricalMeasure_real p hr hK).symm
  exact tendsto_finiteMeasure_of_basisUnions poissonBackwardGapIntensityFinite_ne_zero
    (hRate MeasurableSet.univ hMass) (fun U ↦ hRate (hB U) (hEach U))

theorem ae_tendsto_poissonBackwardGapEmpiricalProbability :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (poissonBackwardGapEmpiricalMeasure r p).normalize) atTop
      (𝓝 (⟨poissonBackwardGapLaw,inferInstance⟩ : ProbabilityMeasure ℝ≥0∞)) := by
  filter_upwards [ae_tendsto_poissonBackwardGapEmpiricalMeasure] with p hp
  have h := FiniteMeasure.tendsto_normalize_of_tendsto hp poissonBackwardGapIntensityFinite_ne_zero
  have he : poissonBackwardGapIntensityFinite.normalize =
      (⟨poissonBackwardGapLaw,inferInstance⟩ : ProbabilityMeasure ℝ≥0∞) :=
    ProbabilityMeasure.toMeasure_injective toMeasure_poissonBackwardGapIntensityFinite_normalize
  rwa [he] at h

end NHBandPoisson.PlanarPoissonSample
