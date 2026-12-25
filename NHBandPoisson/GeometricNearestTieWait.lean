module

public import NHBandPoisson.MeasurableFiniteNearestTieTimes
public import NHBandPoisson.MeasurableSegmentSwitchMeasure
public import NHBandPoisson.PositiveMeasureArrival

/-! Read the first positive geometric tie of a finite configuration.
The value is infinity if the positive ray has no tie. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def geometricNearestTieWait {I : Type*} (x : I → ℂ) : ℝ≥0∞ :=
  positiveMeasureArrival (Measure.count.restrict (nearestTieTimes x))

theorem geometricNearestTieWait_lt_ofReal_iff {I : Type*} (x : I → ℂ) (r : ℝ) :
    geometricNearestTieWait x < ENNReal.ofReal r ↔ (nearestTieTimes x ∩ Ioo 0 r).Nonempty := by
  rw [geometricNearestTieWait,positiveMeasureArrival_lt_ofReal_iff,Measure.restrict_apply measurableSet_Ioo,
    Measure.count_ne_zero_iff,inter_comm]

theorem measurable_geometricNearestTieWait {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    [LinearOrder I] [Encodable I] {X : Ω → I → ℂ}
    (hX : ∀ i, Measurable (fun p ↦ X p i)) :
    Measurable (fun p ↦ geometricNearestTieWait (X p)) := by
  classical
  have hM (r : ℝ) :
      Measurable (fun p ↦ (Measure.count.restrict (nearestTieTimes (X p))) (Ioo 0 r)) := by
    let A := {p | (nearestTieTimes (X p) ∩ Ioo 0 r).Finite}
    let F (p : Ω) := segmentSwitchCountingMeasure (X p) r univ
    have hA : MeasurableSet A := measurableSet_finite_nearestTieTimes_inter_Ioo hX r
    have hF : Measurable F :=
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_segmentSwitchCountingMeasure hX r)
    have hEq : (fun p ↦ (Measure.count.restrict (nearestTieTimes (X p))) (Ioo 0 r)) =
        fun p ↦ if p ∈ A then F p else ∞ := by
      funext p
      rw [Measure.restrict_apply measurableSet_Ioo,inter_comm]
      by_cases hp : p ∈ A
      · rw [ite_eq_left hp]
        change Measure.count (nearestTieTimes (X p) ∩ Ioo 0 r) =
          segmentSwitchCountingMeasure (X p) r univ
        rw [segmentSwitchCountingMeasure,Measure.restrict_apply_univ,
          image_segmentProperTiePairs_eq_of_finite _ _ hp]
      · rw [ite_eq_right hp]
        exact Measure.count_apply_infinite hp
    rw [hEq]
    exact Measurable.ite hA hF measurable_const
  unfold geometricNearestTieWait positiveMeasureArrival
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_eq_fun (hM q) measurable_const) measurable_const measurable_const

private theorem exists_pos_rat_ofReal_between {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ a < ENNReal.ofReal (q:ℝ) ∧ ENNReal.ofReal (q:ℝ) < b := by
  have ha := hab.ne_top
  have hUpper (q : ℚ) (hQ : a.toReal < (q:ℝ)) :
      0 < (q:ℝ) ∧ a < ENNReal.ofReal (q:ℝ) := by
    have hPos := ENNReal.toReal_nonneg.trans_lt hQ
    exact ⟨hPos,by simpa only [ENNReal.ofReal_toReal ha] using (ENNReal.ofReal_lt_ofReal_iff hPos).mpr hQ⟩
  by_cases hb : b = ∞
  · obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one a.toReal)
    exact ⟨q,(hUpper q hq).1,(hUpper q hq).2,hb ▸ ENNReal.ofReal_lt_top⟩
  · have hR := (ENNReal.toReal_lt_toReal ha hb).mpr hab
    obtain ⟨q,hq,hbq⟩ := exists_rat_btwn hR
    have hB : ENNReal.ofReal (q:ℝ) < b := by
      simpa only [ENNReal.ofReal_toReal hb] using
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hq |>.trans hbq)).mpr hbq
    exact ⟨q,(hUpper q hq).1,(hUpper q hq).2,hB⟩

theorem tendsto_ennreal_of_eventually_lt_ofReal_rat {α : Type*} {l : Filter α}
    {f : α → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ q : ℚ, 0 < (q:ℝ) → ∀ᶠ n in l, f n < ENNReal.ofReal (q:ℝ) ↔ b < ENNReal.ofReal (q:ℝ)) :
    Tendsto f l (𝓝 b) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,haq,hqb⟩ := exists_pos_rat_ofReal_between ha
    exact (h q hq).mono fun _ hn ↦ haq.trans_le (not_lt.mp fun hx ↦ hqb.not_gt (hn.mp hx))
  · intro c hc
    obtain ⟨q,hq,hbq,hqc⟩ := exists_pos_rat_ofReal_between hc
    exact (h q hq).mono fun _ hn ↦ (hn.mpr hbq).trans hqc

end NHBandPoisson
