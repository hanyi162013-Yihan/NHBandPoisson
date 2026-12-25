module

public import NHBandPoisson.PoissonGeometricRealIntervalCount
public import NHBandPoisson.PoissonTranslatedRadialLaw
public import NHBandPoisson.SwitchMeasureFiniteEnumeration
public import NHBandPoisson.PoissonSegmentTripleTieNull
public import NHBandPoisson.WeakObservationLawStability

/-! The actual Poisson switch process on a translated real interval
has the same law after the interval's left endpoint is subtracted. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem nearestTieTimes_comp_equiv {I J : Type*} (x : I → ℂ) (e : J ≃ I) :
    nearestTieTimes (x ∘ e) = nearestTieTimes x := by
  ext t
  constructor
  · rintro ⟨i,j,hij,hMin,hEq⟩
    refine ⟨e i,e j,fun h ↦ hij (e.injective h),?_,hEq⟩
    intro k
    obtain ⟨l,rfl⟩ := e.surjective k
    exact hMin l
  · rintro ⟨i,j,hij,hMin,hEq⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    obtain ⟨l,rfl⟩ := e.surjective j
    exact ⟨k,l,fun h ↦ hij (congrArg e h),fun q ↦ hMin (e q),hEq⟩

theorem measurableSet_injective_originDistance :
    MeasurableSet {x : ℕ → ℂ | Injective (fun j ↦ dist (x j) (0 : ℂ))} := by
  have hEq : {x : ℕ → ℂ | Injective (fun j ↦ dist (x j) (0 : ℂ))} =
      ⋂ i : ℕ, ⋂ j : ℕ, {x | i ≠ j ∧ dist (x i) 0 = dist (x j) 0}ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    constructor
    · exact fun h i j hh ↦ hh.1 (h hh.2)
    · exact fun h i j hh ↦ not_not.mp (fun hNe ↦ h i j ⟨hNe,hh⟩)
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · have he : {x : ℕ → ℂ | i ≠ j ∧ dist (x i) 0 = dist (x j) 0} =
        {x | dist (x i) 0 = dist (x j) 0} := by
      ext x
      simp [h]
    rw [he]
    exact (measurableSet_eq_fun ((measurable_pi_apply i).dist measurable_const)
      ((measurable_pi_apply j).dist measurable_const)).compl

theorem measurableSet_noTripleEqualDistanceOnSegment (r : ℝ) :
    MeasurableSet {x : ℕ → ℂ | NoTripleEqualDistanceOnSegment x r} := by
  let A (i j k : ℕ) : Set ((ℕ → ℂ) × ℝ) :=
    {p | dist (p.1 i) (p.2 : ℂ) = dist (p.1 j) (p.2 : ℂ) ∧
      dist (p.1 i) (p.2 : ℂ) = dist (p.1 k) (p.2 : ℂ)}
  let B (i j k : ℕ) := {x : ℕ → ℂ | ∃ t ∈ Icc 0 r, (x,t) ∈ A i j k}
  have hA (i j k : ℕ) : IsClosed (A i j k) := by
    have hD (l : ℕ) : Continuous (fun p : (ℕ → ℂ) × ℝ ↦ dist (p.1 l) (p.2 : ℂ)) :=
      ((continuous_apply l).comp continuous_fst).dist (Complex.continuous_ofReal.comp continuous_snd)
    exact (isClosed_eq (hD i) (hD j)).inter (isClosed_eq (hD i) (hD k))
  have hB (i j k : ℕ) : MeasurableSet (B i j k) :=
    (isClosed_exists_mem_Icc_of_isClosed (a := 0) (b := r) (hA i j k)).measurableSet
  have he : {x : ℕ → ℂ | NoTripleEqualDistanceOnSegment x r} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ k : ℕ, {x | i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ B i j k}ᶜ := by
    ext x
    simp only [NoTripleEqualDistanceOnSegment,mem_ofPred_eq,mem_iInter,mem_compl_iff]
    constructor
    · rintro h i j k ⟨hi,hj,hk,t,ht,hu,hv⟩
      exact h i j k hi hj hk t ht hu hv
    · exact fun h i j k hi hj hk t ht hu hv ↦ h i j k ⟨hi,hj,hk,t,ht,hu,hv⟩
  rw [he]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · simpa [h.1,h.2.1,h.2.2] using (hB i j k).compl
  · have hEmpty : {x | i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ B i j k} = ∅ := by
      ext x
      exact iff_false_intro (fun hx ↦ h ⟨hx.1,hx.2.1,hx.2.2.1⟩)
    simp [hEmpty]

namespace PlanarPoissonSample

def poissonShiftedSwitchObservation (a r : ℝ) (p : State) : FiniteBorelObservation ℝ :=
  segmentSwitchObservation (translatedRadialSpectralPoint (a : ℂ) p) r

theorem measurable_poissonShiftedSwitchObservation (a r : ℝ) :
    Measurable (poissonShiftedSwitchObservation a r) :=
  measurable_segmentSwitchObservation (measurable_translatedRadialSpectralPoint (a : ℂ)) r

theorem map_law_poissonShiftedSwitchObservation (a r : ℝ) :
    law.map (poissonShiftedSwitchObservation a r) =
      law.map (fun p ↦ segmentSwitchObservation (radialSpectralPoint p) r) := by
  have hF : Measurable (fun x : ℕ → ℂ ↦ segmentSwitchObservation x r) :=
    measurable_segmentSwitchObservation measurable_pi_apply r
  change law.map ((fun x : ℕ → ℂ ↦ segmentSwitchObservation x r) ∘ translatedRadialSpectralPoint (a : ℂ)) =
    law.map ((fun x : ℕ → ℂ ↦ segmentSwitchObservation x r) ∘ radialSpectralPoint)
  rw [← Measure.map_map hF (measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint (a : ℂ))),
    ← Measure.map_map hF (measurable_pi_iff.mpr measurable_radialSpectralPoint),map_law_translatedRadialSpectralPoint]

theorem ae_nearestTieTimes_inter_Ioo_translate (a r : ℝ) :
    ∀ᵐ p ∂law, nearestTieTimes (radialSpectralPoint p) ∩ Ioo a (a+r) =
      (fun t : ℝ ↦ a+t) '' (nearestTieTimes (translatedRadialSpectralPoint (a : ℂ) p) ∩ Ioo 0 r) := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances (a : ℂ),
    ae_tendsto_radialSpectralPoint_dist_atTop (a : ℂ)] with p hI hT
  let X := radialSpectralPoint p
  let s (j : ℕ) := dist (X j) (a : ℂ)
  let L := escapingSequenceRankLabel s
  let R := escapingSequenceRank s
  have hRL (j : ℕ) : R (L j) = j := escapingSequenceRank_rankLabel hT hI j
  have hL : Bijective L :=
    ⟨fun i j h ↦ (hRL i).symm.trans ((congrArg R h).trans (hRL j)),
      fun j ↦ ⟨R j,escapingSequenceRank_injective hT hI (hRL (R j))⟩⟩
  have hEq : nearestTieTimes (translatedRadialSpectralPoint (a : ℂ) p) =
      nearestTieTimes (fun j ↦ X j-(a : ℂ)) := by
    have hF : translatedRadialSpectralPoint (a : ℂ) p = (fun j : ℕ ↦ X j-(a : ℂ)) ∘ L := rfl
    rw [hF,← Equiv.coe_ofBijective L hL]
    exact nearestTieTimes_comp_equiv _ _
  rw [nearestTieTimes_realInterval_eq_image_shift X a (a+r),add_sub_cancel_left,hEq]

theorem ae_translatedRadialSpectralPoint_of_ae {P : (ℕ → ℂ) → Prop} (a : ℝ)
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ p ∂law, P (radialSpectralPoint p)) :
    ∀ᵐ p ∂law, P (translatedRadialSpectralPoint (a : ℂ) p) := by
  have hF := measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint (a : ℂ))
  have hG := measurable_pi_iff.mpr measurable_radialSpectralPoint
  apply (ae_map_iff hF.aemeasurable hP).mp
  rw [map_law_translatedRadialSpectralPoint]
  exact (ae_map_iff hG.aemeasurable hP).mpr h

theorem ae_poissonShiftedSwitchObservation_on_interval (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ p ∂law,
      ((poissonShiftedSwitchObservation a r p).finiteMeasure : Measure ℝ).map (fun t ↦ a+t) =
        Measure.count.restrict (nearestTieTimes (radialSpectralPoint p) ∩ Ioo a (a+r)) := by
  let F := translatedRadialSpectralPoint (a : ℂ)
  let K (x : ℕ → ℂ) := segmentPairTime x '' segmentProperTiePairs x r
  have h0 : ∀ᵐ p ∂law, Injective (fun j ↦ dist (F p j) (0 : ℂ)) :=
    ae_translatedRadialSpectralPoint_of_ae a measurableSet_injective_originDistance
      (ae_distinct_radialSpectralPoint_distances 0)
  have hTriple : ∀ᵐ p ∂law, NoTripleEqualDistanceOnSegment (F p) r :=
    ae_translatedRadialSpectralPoint_of_ae a (measurableSet_noTripleEqualDistanceOnSegment r)
      (ae_no_tripleEqualDistance_on_segment r)
  have hMeas : MeasurableSet {x : ℕ → ℂ | (K x).Finite} := by
    have hF : Measurable (fun x : ℕ → ℂ ↦ segmentSwitchCountingMeasure x r) :=
      measurable_segmentSwitchCountingMeasure measurable_pi_apply r
    have he : {x : ℕ → ℂ | (K x).Finite} =
        (fun x : ℕ → ℂ ↦ segmentSwitchCountingMeasure x r) ⁻¹' {M | IsFiniteMeasure M} := by
      ext x
      change (K x).Finite ↔ IsFiniteMeasure (segmentSwitchCountingMeasure x r)
      rw [isFiniteMeasure_iff,segmentSwitchCountingMeasure,Measure.restrict_apply_univ,
        Measure.count_apply_lt_top]
    rw [he]
    exact hF FiniteMeasure.measurableSet_isFiniteMeasure
  have hFinite : ∀ᵐ p ∂law, (K (F p)).Finite :=
    ae_translatedRadialSpectralPoint_of_ae a hMeas
      ((ae_segmentNearestTieTimes_finite hr).mono fun p h ↦ h.subset (image_segmentProperTiePairs_subset _ _))
  filter_upwards [h0,hTriple,hFinite,ae_nearestTieTimes_inter_Ioo_translate a r] with p h0 hTriple hFin hShift
  change ((segmentSwitchFiniteMeasure (F p) r : Measure ℝ).map (fun t ↦ a+t)) = _
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image _ _ hFin,hShift,
    ← (bijOn_segmentPairTime (F p) r h0 hTriple).image_eq]
  let g (t : ℝ) := a+t
  have hg : Measurable g := continuous_const.add continuous_id |>.measurable
  have hInj : Injective g := fun _ _ h ↦ add_left_cancel h
  ext B hB
  rw [Measure.map_apply hg hB,Measure.restrict_apply (hg hB),Measure.restrict_apply hB]
  have he : g '' (g ⁻¹' B ∩ K (F p)) = B ∩ g '' K (F p) := by
    ext t
    constructor
    · rintro ⟨u,⟨hB,hK⟩,rfl⟩
      exact ⟨hB,⟨u,hK,rfl⟩⟩
    · rintro ⟨hB,u,hK,rfl⟩
      exact ⟨u,⟨hB,hK⟩,rfl⟩
  change Measure.count (g ⁻¹' B ∩ K (F p)) = Measure.count (B ∩ g '' K (F p))
  rw [← he,Measure.count_injective_image hInj]

end PlanarPoissonSample

end NHBandPoisson
