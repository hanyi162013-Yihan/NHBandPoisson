module

public import NHBandPoisson.PoissonSwitchWaitingTimes
public import NHBandPoisson.LocallyFiniteCountArrival

/-! The two waiting times are attained at the nearest geometric
switch on their respective sides of the observation point. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem isLocallyFiniteMeasure_map_realHomeomorph (e : ℝ ≃ₜ ℝ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.map e) := by
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨S,hS,hOpen,hFin⟩ := μ.exists_isOpen_measure_lt_top (e.symm t)
  have hSe : e ⁻¹' (e '' S) = S := preimage_image_eq _ e.injective
  have hO := e.isOpenMap S hOpen
  refine ⟨e '' S,hO.mem_nhds ⟨e.symm t,hS,e.apply_symm_apply _⟩,?_⟩
  rw [Measure.map_apply e.continuous.measurable hO.measurableSet,hSe]
  exact hFin

theorem exists_positiveArrival_from_realHomeomorph (e : ℝ ≃ₜ ℝ)
    (Q : LocallyFiniteBorelObservation ℝ) (K : Set ℝ) (hQ : Q.measure = Measure.count.restrict K)
    (h : (Q.measure.map e) (Ioi 0) ≠ 0) :
    ∃ t, IsLeast (Ioi 0 ∩ e '' K) t ∧
      positiveMeasureArrival (Q.measure.map e) = ENNReal.ofReal t := by
  let M := Q.measure.map e
  let S := e '' K
  have : IsLocallyFiniteMeasure M := isLocallyFiniteMeasure_map_realHomeomorph e _
  have hM : M = Measure.count.restrict S := by
    rw [show M = Q.measure.map e from rfl,hQ]
    exact map_count_restrict_of_injective e.continuous.measurable e.injective _
  have : IsLocallyFiniteMeasure (Measure.count.restrict S) := hM ▸ inferInstance
  have hNonempty : (Ioi 0 ∩ S).Nonempty := by
    by_contra! hE
    apply h
    change M (Ioi 0) = 0
    rw [hM,Measure.restrict_apply measurableSet_Ioi,hE,measure_empty]
  obtain ⟨t,ht⟩ := exists_isLeast_positive_of_locallyFinite_count S hNonempty
  refine ⟨t,ht,?_⟩
  change positiveMeasureArrival M = _
  rw [hM,positiveMeasureArrival_count_eq_of_isLeast ht]

namespace PlanarPoissonSample

private theorem ae_exists_positiveArrival_from_realHomeomorph (e : ℝ ≃ₜ ℝ)
    (h : ∀ᵐ p ∂law, ((poissonLineSwitchObservation p).measure.map e) (Ioi 0) ≠ 0) :
    ∀ᵐ p ∂law, ∃ t, IsLeast (Ioi 0 ∩ e '' nearestTieTimes (radialSpectralPoint p)) t ∧
      positiveMeasureArrival ((poissonLineSwitchObservation p).measure.map e) = ENNReal.ofReal t := by
  filter_upwards [h,ae_poissonLineSwitchObservation_measure_eq_count] with p hp he
  exact exists_positiveArrival_from_realHomeomorph e _ _ he hp

theorem ae_forwardSwitchWait_eq_first (a : ℝ) :
    ∀ᵐ p ∂law, ∃ t, IsLeast (Ioi 0 ∩ (fun u : ℝ ↦ u-a) '' nearestTieTimes (radialSpectralPoint p)) t ∧
      forwardSwitchWait a p = ENNReal.ofReal t := by
  apply ae_exists_positiveArrival_from_realHomeomorph (Homeomorph.subRight a)
  filter_upwards [ae_forwardSwitchWait_lt_top a] with p hp
  exact (positiveMeasureArrival_lt_top_iff _).mp hp

theorem ae_backwardSwitchWait_eq_first (a : ℝ) :
    ∀ᵐ p ∂law, ∃ t, IsLeast (Ioi 0 ∩ (fun u : ℝ ↦ a-u) '' nearestTieTimes (radialSpectralPoint p)) t ∧
      backwardSwitchWait a p = ENNReal.ofReal t := by
  apply ae_exists_positiveArrival_from_realHomeomorph (Homeomorph.subLeft a)
  filter_upwards [ae_backwardSwitchWait_lt_top a] with p hp
  exact (positiveMeasureArrival_lt_top_iff _).mp hp

theorem ae_forwardSwitchWait_pos (a : ℝ) : ∀ᵐ p ∂law, 0 < forwardSwitchWait a p := by
  filter_upwards [ae_forwardSwitchWait_eq_first a] with p ⟨t,ht,he⟩
  rw [he,ENNReal.ofReal_pos]
  exact ht.1.1

theorem ae_backwardSwitchWait_pos (a : ℝ) : ∀ᵐ p ∂law, 0 < backwardSwitchWait a p := by
  filter_upwards [ae_backwardSwitchWait_eq_first a] with p ⟨t,ht,he⟩
  rw [he,ENNReal.ofReal_pos]
  exact ht.1.1

end PlanarPoissonSample

end NHBandPoisson
