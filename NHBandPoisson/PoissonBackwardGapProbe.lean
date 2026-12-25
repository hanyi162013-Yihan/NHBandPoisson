module

public import NHBandPoisson.PoissonBackwardGapIntensity

/-! A switch in (0,h) whose predecessor is at or before -s is
exactly the first switch there after a void interval (-s,0). -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace NHBandPoisson

theorem backwardGapOfMeasure_ge_ofReal_iff (M : LocallyFiniteBorelObservation ℝ) (t r : ℝ) :
    ENNReal.ofReal r ≤ backwardGapOfMeasure M t ↔ M.measure (Ioo (t-r) t) = 0 := by
  rw [← not_lt,backwardGapOfMeasure,positiveMeasureArrival_lt_ofReal_iff,not_not,
    Measure.map_apply (f := fun y : ℝ ↦ t-y) (measurable_const.sub measurable_id) measurableSet_Ioo]
  have he : (fun y : ℝ ↦ t-y) ⁻¹' Ioo 0 r = Ioo (t-r) t := by
    ext y
    change (0 < t-y ∧ t-y < r) ↔ (t-r < y ∧ y < t)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he]

def backwardGapProbeRegion (s h : ℝ) : Set (ℝ × ℝ≥0∞) :=
  {q | q.1 ∈ Ioo 0 h ∧ ENNReal.ofReal (s+q.1) ≤ q.2}

theorem measurableSet_backwardGapProbeRegion (s h : ℝ) : MeasurableSet (backwardGapProbeRegion s h) :=
  (measurable_fst measurableSet_Ioo).inter
    (measurableSet_le (measurable_fst.const_add s).ennreal_ofReal measurable_snd)

private theorem count_firstPositiveAfterVoid (K : Set ℝ) [IsLocallyFiniteMeasure (Measure.count.restrict K)]
    (hK : (0:ℝ) ∉ K) {s h : ℝ} (hs : 0 ≤ s) :
    Measure.count ({t : ℝ | t ∈ Ioo 0 h ∧ Ioo (-s) t ∩ K = ∅} ∩ K) =
      if Ioo (-s) 0 ∩ K = ∅ ∧ (Ioo 0 h ∩ K).Nonempty then 1 else 0 := by
  let C := {t : ℝ | t ∈ Ioo 0 h ∧ Ioo (-s) t ∩ K = ∅} ∩ K
  have hImp {t : ℝ} (ht : t ∈ C) : Ioo (-s) 0 ∩ K = ∅ ∧ (Ioo 0 h ∩ K).Nonempty := by
    refine ⟨eq_empty_of_forall_notMem ?_,⟨t,ht.1.1,ht.2⟩⟩
    intro u hu
    have huT : u ∈ Ioo (-s) t ∩ K := ⟨⟨hu.1.1,hu.1.2.trans ht.1.1.1⟩,hu.2⟩
    rw [ht.1.2] at huT
    exact (notMem_empty _ huT)
  by_cases hE : Ioo (-s) 0 ∩ K = ∅ ∧ (Ioo 0 h ∩ K).Nonempty
  · rw [ite_eq_left hE]
    have hFin : (Ioo 0 h ∩ K).Finite := by
      apply Measure.count_apply_lt_top.mp
      have hFin : (Measure.count.restrict K) (Icc 0 h) < ∞ := isCompact_Icc.measure_lt_top
      rw [Measure.restrict_apply measurableSet_Icc] at hFin
      exact lt_of_le_of_lt (measure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self)) hFin
    obtain ⟨t,ht⟩ := hFin.isCompact.exists_isLeast hE.2
    have htC : t ∈ C := by
      refine ⟨⟨ht.1.1,eq_empty_of_forall_notMem ?_⟩,ht.1.2⟩
      intro u hu
      rcases lt_trichotomy u 0 with hu₀ | hu₀ | hu₀
      · have hm : u ∈ Ioo (-s) 0 ∩ K := ⟨⟨hu.1.1,hu₀⟩,hu.2⟩
        rw [hE.1] at hm
        exact notMem_empty _ hm
      · exact hK (hu₀ ▸ hu.2)
      · exact (ht.2 ⟨⟨hu₀,hu.1.2.trans ht.1.1.2⟩,hu.2⟩).not_gt hu.1.2
    have hEq : C = {t} := by
      ext u
      constructor
      · intro hu
        have htu : t ≤ u := ht.2 ⟨hu.1.1,hu.2⟩
        have hNot : ¬ t < u := by
          intro hlt
          have hm : t ∈ Ioo (-s) u ∩ K := ⟨⟨(neg_nonpos.mpr hs).trans_lt ht.1.1.1,hlt⟩,ht.1.2⟩
          rw [hu.1.2] at hm
          exact notMem_empty _ hm
        exact mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hNot) htu)
      · rintro rfl
        exact htC
    change Measure.count C = 1
    rw [hEq,Measure.count_singleton]
  · rw [ite_eq_right hE]
    change Measure.count C = 0
    rw [Measure.count_eq_zero_iff]
    exact eq_empty_of_forall_notMem fun _ ht ↦ hE (hImp ht)

namespace PlanarPoissonSample

def switchAfterVoidEvent (s h : ℝ) : Set State :=
  {p | poissonLineSwitchCount (Ioo (-s) 0) p = 0 ∧ poissonLineSwitchCount (Ioo 0 h) p ≠ 0}

theorem measurableSet_switchAfterVoidEvent (s h : ℝ) : MeasurableSet (switchAfterVoidEvent s h) :=
  (measurableSet_eq_fun (measurable_poissonLineSwitchCount measurableSet_Ioo) measurable_const).inter
    (measurableSet_eq_fun (measurable_poissonLineSwitchCount measurableSet_Ioo) measurable_const).compl

theorem ae_lineBackwardGapMeasure_probe_eq_indicator {s h : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ p ∂law, lineBackwardGapMeasure (poissonLineSwitchObservation p) (backwardGapProbeRegion s h) =
      (switchAfterVoidEvent s h).indicator (1 : State → ℝ≥0∞) p := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count,
    ae_distinct_radialSpectralPoint_distances (0:ℂ)] with p hCount hInj
  let M := poissonLineSwitchObservation p
  let K := nearestTieTimes (radialSpectralPoint p)
  let F (t : ℝ) := (t,backwardGapOfMeasure M t)
  have hK : (0:ℝ) ∉ K := by
    rintro ⟨i,j,hij,_,he⟩
    exact hij (hInj he)
  have hM : M.measure = Measure.count.restrict K := hCount
  have : IsLocallyFiniteMeasure (Measure.count.restrict K) := hM ▸ M.locallyFinite
  have hS : MeasurableSet (F ⁻¹' backwardGapProbeRegion s h) :=
    (measurable_backwardGapPair M) (measurableSet_backwardGapProbeRegion s h)
  have hPre : F ⁻¹' backwardGapProbeRegion s h = {t | t ∈ Ioo 0 h ∧ Ioo (-s) t ∩ K = ∅} := by
    ext t
    change (t ∈ Ioo 0 h ∧ ENNReal.ofReal (s+t) ≤ backwardGapOfMeasure M t) ↔ _
    rw [backwardGapOfMeasure_ge_ofReal_iff,show t-(s+t) = -s by ring,
      hM,Measure.restrict_apply measurableSet_Ioo,Measure.count_eq_zero_iff]
    rfl
  have hE : p ∈ switchAfterVoidEvent s h ↔ Ioo (-s) 0 ∩ K = ∅ ∧ (Ioo 0 h ∩ K).Nonempty := by
    change (M.measure (Ioo (-s) 0) = 0 ∧ M.measure (Ioo 0 h) ≠ 0) ↔ _
    rw [hM,Measure.restrict_apply measurableSet_Ioo,Measure.restrict_apply measurableSet_Ioo,
      Measure.count_eq_zero_iff,Measure.count_ne_zero_iff]
  change M.measure.map F (backwardGapProbeRegion s h) = _
  rw [Measure.map_apply (measurable_backwardGapPair M) (measurableSet_backwardGapProbeRegion s h),
    hM,Measure.restrict_apply hS,hPre,count_firstPositiveAfterVoid K hK hs,Set.indicator_apply,hE]
  split_ifs <;> rfl

theorem expectedPoissonLineBackwardGapMeasure_probe_eq {s h : ℝ} (hs : 0 ≤ s) :
    expectedPoissonLineBackwardGapMeasure (backwardGapProbeRegion s h) = law (switchAfterVoidEvent s h) := by
  rw [expectedPoissonLineBackwardGapMeasure_apply (measurableSet_backwardGapProbeRegion s h),
    lintegral_congr_ae (ae_lineBackwardGapMeasure_probe_eq_indicator hs),
    lintegral_indicator_one (measurableSet_switchAfterVoidEvent s h)]

end PlanarPoissonSample

end NHBandPoisson
