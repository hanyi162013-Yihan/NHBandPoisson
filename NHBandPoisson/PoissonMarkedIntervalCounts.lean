module

public import NHBandPoisson.PoissonCenteredMarkEmpiricalLaw

/-! Splitting an interval separates its marked counts into two open
pieces and the possible switch at their common boundary. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem poissonCenteredMarkCount_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) (p : State) :
    poissonCenteredMarkCount (Ioo a c) K p =
      poissonCenteredMarkCount (Ioo a b) K p + poissonCenteredMarkCount (Ioo b c) K p +
        poissonCenteredMarkCount ({b} ∩ Ioo a c) K p := by
  have hU : Ioo a c = (Ioo a b ∪ Ioo b c) ∪ ({b} ∩ Ioo a c) := by
    ext t
    constructor
    · intro ht
      rcases lt_trichotomy t b with h | rfl | h
      · exact Or.inl (Or.inl ⟨ht.1,h⟩)
      · exact Or.inr ⟨rfl,ht⟩
      · exact Or.inl (Or.inr ⟨h,ht.2⟩)
    · rintro ((ht | ht) | ht)
      · exact ⟨ht.1,ht.2.trans_le hbc⟩
      · exact ⟨hab.trans_lt ht.1,ht.2⟩
      · exact ht.2
  have hD₀ : Disjoint (Ioo a b ×ˢ K) (Ioo b c ×ˢ K) :=
    disjoint_left.mpr fun _ h₀ h₁ ↦ h₀.1.2.not_gt h₁.1.1
  have hD₁ : Disjoint ((Ioo a b ×ˢ K) ∪ (Ioo b c ×ˢ K)) (({b} ∩ Ioo a c) ×ˢ K) := by
    refine disjoint_left.mpr ?_
    rintro q (h | h) hq
    · exact h.1.2.ne hq.1.1
    · exact h.1.1.ne' hq.1.1
  unfold poissonCenteredMarkCount
  nth_rw 1 [hU]
  rw [Set.union_prod,Set.union_prod,measure_union hD₁ (((measurableSet_singleton b).inter measurableSet_Ioo).prod hK),
    measure_union hD₀ (measurableSet_Ioo.prod hK)]

theorem poissonCenteredMarkCount_singleton_le_one {p : State}
    (hP : (poissonCenteredLineSwitchMeasure p).map Prod.fst =
      Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)))
    (t : ℝ) (K : Set (ℂ × ℂ)) :
    poissonCenteredMarkCount {t} K p ≤ 1 := by
  calc
    _ ≤ poissonCenteredLineSwitchMeasure p (Prod.fst ⁻¹' {t}) :=
      measure_mono (prod_subset_preimage_fst _ _)
    _ = (Measure.count.restrict (nearestTieTimes (radialSpectralPoint p))) {t} := by
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton t),hP]
    _ ≤ 1 := by
      rw [← Measure.count_singleton t]
      exact Measure.restrict_le_self _

theorem tendsto_poissonCenteredMarkCumulativeRate {K : Set (ℂ × ℂ)} {p : State}
    (hRate : Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r) atTop
      (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 (t*r)) K p).toReal/r) atTop
      (𝓝 (t*(poissonCenteredSwitchMarkIntensity K).toReal)) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simpa only [zero_mul,Ioo_self,empty_prod,poissonCenteredMarkCount,measure_empty,ENNReal.toReal_zero,zero_div]
      using (tendsto_const_nhds (x := (0:ℝ)))
  · have hT : Tendsto (fun r : ℝ ↦ t*r) atTop atTop := (tendsto_const_mul_atTop_of_pos h).mpr tendsto_id
    refine ((hRate.comp hT).const_mul t).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change t*((poissonCenteredMarkCount (Ioo 0 (t*r)) K p).toReal/(t*r)) = _
    field_simp [h.ne',hr.ne']

theorem tendsto_poissonCenteredMarkRate_interval {K : Set (ℂ × ℂ)} (hK : MeasurableSet K)
    {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop)
    (hSimple : (poissonCenteredLineSwitchMeasure p).map Prod.fst =
      Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)))
    (hRate : Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo 0 r) K p).toReal/r) atTop
      (𝓝 (poissonCenteredSwitchMarkIntensity K).toReal))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun r : ℝ ↦ (poissonCenteredMarkCount (Ioo (a*r) (b*r)) K p).toReal/r) atTop
      (𝓝 ((b-a)*(poissonCenteredSwitchMarkIntensity K).toReal)) := by
  let E (r : ℝ) := poissonCenteredMarkCount ({a*r} ∩ Ioo 0 (b*r)) K p
  have hBound (r : ℝ) : E r ≤ 1 :=
    (measure_mono (Set.prod_mono inter_subset_left Subset.rfl)).trans
      (poissonCenteredMarkCount_singleton_le_one hSimple (a*r) K)
  have hZero : Tendsto (fun r : ℝ ↦ (E r).toReal/r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.congr (fun r : ℝ ↦ (one_div r).symm)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact div_nonneg ENNReal.toReal_nonneg hr.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact div_le_div_of_nonneg_right (by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hBound r)) hr.le
  have hA := tendsto_poissonCenteredMarkCumulativeRate hRate ha
  have hB := tendsto_poissonCenteredMarkCumulativeRate hRate (ha.trans hab)
  have hTarget := (hB.sub hA).sub hZero
  rw [sub_zero,← sub_mul] at hTarget
  refine hTarget.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hAe : (poissonCenteredMarkCount (Ioo 0 (a*r)) K p) ≠ ∞ := by
    obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP 0 (a*r) hK
    rw [hk]
    exact ENNReal.natCast_ne_top _
  have hBe : (poissonCenteredMarkCount (Ioo (a*r) (b*r)) K p) ≠ ∞ := by
    obtain ⟨k,hk⟩ := poissonCenteredMarkCount_Ioo_eq_nat hP (a*r) (b*r) hK
    rw [hk]
    exact ENNReal.natCast_ne_top _
  have hE : E r ≠ ∞ := ne_of_lt ((hBound r).trans_lt ENNReal.one_lt_top)
  have he := congrArg ENNReal.toReal (poissonCenteredMarkCount_Ioo_split
    (mul_nonneg ha hr.le) (mul_le_mul_of_nonneg_right hab hr.le) hK p)
  change (poissonCenteredMarkCount (Ioo 0 (b*r)) K p).toReal =
    (poissonCenteredMarkCount (Ioo 0 (a*r)) K p +
      poissonCenteredMarkCount (Ioo (a*r) (b*r)) K p + E r).toReal at he
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hAe,hBe⟩) hE,ENNReal.toReal_add hAe hBe] at he
  change (poissonCenteredMarkCount (Ioo 0 (b*r)) K p).toReal/r -
      (poissonCenteredMarkCount (Ioo 0 (a*r)) K p).toReal/r - (E r).toReal/r = _
  rw [he]
  ring

end NHBandPoisson.PlanarPoissonSample
