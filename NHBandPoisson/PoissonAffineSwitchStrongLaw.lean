module

public import NHBandPoisson.PoissonAffineSwitchProcess
public import NHBandPoisson.PoissonSwitchStrongLaw

/-! The strong switch-rate law holds jointly on countably many
prescribed affine lines and unit directions. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 11000000 in
theorem ae_tendsto_ncard_affineNearestTieTimes_div (a u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ ((affineNearestTieTimes (radialSpectralPoint p) a u ∩ Ioo 0 r).ncard:ℝ)/r)
      atTop (𝓝 (4/Real.pi)) := by
  let R (n : ℕ) (Q : LocallyFiniteBorelObservation ℝ) := Q.measure.real (Ioo 0 (n:ℝ))/(n:ℝ)
  have hR (n : ℕ) : Measurable (R n) :=
    (((Measure.measurable_coe measurableSet_Ioo).comp LocallyFiniteBorelObservation.measurable_measure).ennreal_toReal).div_const _
  let E := {Q : LocallyFiniteBorelObservation ℝ | Tendsto (fun n ↦ R n Q) atTop (𝓝 (4/Real.pi))}
  have hE : MeasurableSet E := measurableSet_tendsto (𝓝 (4/Real.pi)) hR
  have hUnder : ∀ᵐ p ∂law, Tendsto (fun n ↦ R n (affineSwitchObservation a u p)) atTop (𝓝 (4/Real.pi)) := by
    apply (ae_map_iff (measurable_affineSwitchObservation a u).aemeasurable hE).mp
    rw [map_law_affineSwitchObservation a u hu]
    exact (ae_map_iff measurable_poissonLineSwitchObservation.aemeasurable hE).mpr ae_tendsto_poissonLineSwitchRate_nat
  filter_upwards [hUnder,ae_affineSwitchObservation_measure_eq_count a u hu] with p hT hp
  let Q := (affineSwitchObservation a u p).measure
  let K := affineNearestTieTimes (radialSpectralPoint p) a u
  let C (r : ℝ) := Q.real (Ioo 0 r)
  have hC : Monotone C := fun _ _ h ↦ measureReal_mono (Ioo_subset_Ioo_right h)
    ((measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := Q))).ne
  have hFull : Tendsto (fun r ↦ C r/r) atTop (𝓝 (4/Real.pi)) :=
    tendsto_realCount_div_of_nat hC (fun _ ↦ measureReal_nonneg) hT
  refine hFull.congr fun r ↦ ?_
  have hFin : Q (Ioo 0 r) < ∞ :=
    (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := Q))
  have he : Q (Ioo 0 r) = Measure.count (Ioo 0 r ∩ K) := by
    change (affineSwitchObservation a u p).measure (Ioo 0 r) = _
    rw [hp,Measure.restrict_apply measurableSet_Ioo]
  have hf := Measure.count_apply_lt_top.mp (he ▸ hFin)
  change (Q (Ioo 0 r)).toReal/r = ((K ∩ Ioo 0 r).ncard:ℝ)/r
  rw [he,Measure.count_apply hf.measurableSet,← hf.cast_ncard_eq,inter_comm]
  simp

theorem ae_tendsto_ncard_affineNearestTieTimes_div_family {I : Type*} [Countable I]
    (a u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ∀ᵐ p ∂law, ∀ i, Tendsto (fun r : ℝ ↦
      ((affineNearestTieTimes (radialSpectralPoint p) (a i) (u i) ∩ Ioo 0 r).ncard:ℝ)/r)
      atTop (𝓝 (4/Real.pi)) :=
  ae_all_iff.mpr fun i ↦ ae_tendsto_ncard_affineNearestTieTimes_div (a i) (u i) (hu i)

end NHBandPoisson.PlanarPoissonSample
