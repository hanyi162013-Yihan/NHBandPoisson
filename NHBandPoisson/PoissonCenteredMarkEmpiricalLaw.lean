module

public import NHBandPoisson.PoissonCenteredMarkStrongLaw
public import NHBandPoisson.PoissonAffineCenteredSwitchIntensity
public import NHBandPoisson.WeakConvergenceBasisUnions

/-! The empirical mark measure per unit length converges weakly
almost surely to the fixed centered switch intensity. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonCenteredMarkEmpiricalMeasure (r : ℝ) (p : State) : FiniteMeasure (ℂ × ℂ) :=
  (1/r:ℝ).toNNReal • ((finiteOrZeroMeasure
    ((poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r))).map Prod.snd)

def poissonCenteredSwitchMarkIntensityFinite : FiniteMeasure (ℂ × ℂ) :=
  ⟨poissonCenteredSwitchMarkIntensity,inferInstance⟩

theorem poissonCenteredMarkEmpiricalMeasure_real {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop)
    {r : ℝ} (hr : 0 < r) {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) :
    (poissonCenteredMarkEmpiricalMeasure r p : Measure (ℂ × ℂ)).real K =
      (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r := by
  let M := (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r)
  have hM : ((centeredSegmentSwitchObservation (radialSpectralPoint p) r).finiteMeasure :
      Measure SegmentSwitchMark) = M := centeredSegmentSwitchObservation_measure_eq_restrict hP r
  have : IsFiniteMeasure M := hM ▸ inferInstance
  change ((1/r:ℝ).toNNReal • ((finiteOrZeroMeasure M).map Prod.snd) :
    FiniteMeasure (ℂ × ℂ)).toMeasure.real K = _
  rw [FiniteMeasure.toMeasure_smul,measureReal_def,Measure.smul_apply,FiniteMeasure.toMeasure_map,
    finiteOrZeroMeasure_coe,Measure.map_apply measurable_snd hK,
    show M = (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r) from rfl,
    Measure.restrict_apply (measurable_snd hK),inter_comm,← Set.prod_eq,← poissonCenteredMarkCount]
  change ((ENNReal.ofReal (1/r))*(poissonCenteredMarkCount (Ioo 0 r) K p)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),one_div,mul_comm,← div_eq_mul_inv]

theorem poissonCenteredSwitchMarkIntensityFinite_nonzero :
    poissonCenteredSwitchMarkIntensityFinite ≠ 0 := by
  apply poissonCenteredSwitchMarkIntensityFinite.mass_nonzero_iff.mp
  intro h
  have hE : poissonCenteredSwitchMarkIntensity univ = 0 := by
    change (poissonCenteredSwitchMarkIntensityFinite : Measure (ℂ × ℂ)) univ = 0
    rw [← FiniteMeasure.ennreal_mass,h,ENNReal.coe_zero]
  rw [poissonCenteredSwitchMarkIntensity_univ] at hE
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hE

theorem ae_tendsto_poissonCenteredMarkEmpiricalMeasure :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonCenteredMarkEmpiricalMeasure r p) atTop
      (𝓝 poissonCenteredSwitchMarkIntensityFinite) := by
  let B := countableBasisUnion (ℂ × ℂ)
  have hB U : MeasurableSet (B U) := (isOpen_countableBasisUnion U).measurableSet
  filter_upwards [ae_tendsto_poissonCenteredMarkRate_family B hB,
    ae_tendsto_poissonCenteredMarkRate (K := univ) MeasurableSet.univ,
    ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hEach hMass hP
  have hP' : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop := by
    simpa only [dist_zero_right] using hP
  have hRate {K : Set (ℂ × ℂ)} (hK : MeasurableSet K)
      (h : Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r) atTop
        (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal)) :
      Tendsto (fun r : ℝ ↦ poissonCenteredMarkEmpiricalMeasure r p K) atTop
        (𝓝 (poissonCenteredSwitchMarkIntensityFinite K)) := by
    apply NNReal.tendsto_coe.mp
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (poissonCenteredMarkEmpiricalMeasure_real hP' hr hK).symm
  exact tendsto_finiteMeasure_of_basisUnions poissonCenteredSwitchMarkIntensityFinite_nonzero
    (hRate MeasurableSet.univ hMass) (fun U ↦ hRate (hB U) (hEach U))

theorem ae_tendsto_poissonCenteredMarkEmpiricalProbability :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (poissonCenteredMarkEmpiricalMeasure r p).normalize) atTop
      (𝓝 poissonCenteredSwitchMarkIntensityFinite.normalize) :=
  ae_tendsto_poissonCenteredMarkEmpiricalMeasure.mono fun _ h ↦
    FiniteMeasure.tendsto_normalize_of_tendsto h poissonCenteredSwitchMarkIntensityFinite_nonzero

end NHBandPoisson.PlanarPoissonSample
