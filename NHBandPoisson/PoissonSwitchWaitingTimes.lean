module

public import NHBandPoisson.PositiveMeasureArrival
public import NHBandPoisson.PoissonLineSwitchUnbounded

/-! At a fixed real observation point, the left and right waiting
times have joint survival given by the nearest-winner coincidence
profile at the sum of the two requested distances. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def forwardSwitchWait (a : ℝ) (p : State) : ℝ≥0∞ :=
  positiveMeasureArrival ((poissonLineSwitchObservation p).measure.map (fun x ↦ x-a))

def backwardSwitchWait (a : ℝ) (p : State) : ℝ≥0∞ :=
  positiveMeasureArrival ((poissonLineSwitchObservation p).measure.map (fun x ↦ a-x))

theorem measurable_forwardSwitchWait (a : ℝ) : Measurable (forwardSwitchWait a) :=
  measurable_positiveMeasureArrival.comp ((Measure.measurable_map _ (measurable_id.sub_const a)).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp measurable_poissonLineSwitchObservation))

theorem measurable_backwardSwitchWait (a : ℝ) : Measurable (backwardSwitchWait a) :=
  measurable_positiveMeasureArrival.comp ((Measure.measurable_map _ (measurable_const.sub measurable_id)).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp measurable_poissonLineSwitchObservation))

theorem forwardSwitchWait_lt_ofReal_iff (a t : ℝ) (p : State) :
    forwardSwitchWait a p < ENNReal.ofReal t ↔ poissonLineSwitchCount (Ioo a (a+t)) p ≠ 0 := by
  rw [forwardSwitchWait,positiveMeasureArrival_lt_ofReal_iff,
    Measure.map_apply (f := fun x : ℝ ↦ x-a) (measurable_id.sub_const a) measurableSet_Ioo]
  have h : (fun x : ℝ ↦ x-a) ⁻¹' Ioo 0 t = Ioo a (a+t) := by
    ext x
    change (0 < x-a ∧ x-a < t) ↔ (a < x ∧ x < a+t)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [h]
  rfl

theorem backwardSwitchWait_lt_ofReal_iff (a t : ℝ) (p : State) :
    backwardSwitchWait a p < ENNReal.ofReal t ↔ poissonLineSwitchCount (Ioo (a-t) a) p ≠ 0 := by
  rw [backwardSwitchWait,positiveMeasureArrival_lt_ofReal_iff,
    Measure.map_apply (f := fun x : ℝ ↦ a-x) (measurable_const.sub measurable_id) measurableSet_Ioo]
  have h : (fun x : ℝ ↦ a-x) ⁻¹' Ioo 0 t = Ioo (a-t) a := by
    ext x
    change (0 < a-x ∧ a-x < t) ↔ (a-t < x ∧ x < a)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [h]
  rfl

theorem ae_forwardSwitchWait_lt_top (a : ℝ) : ∀ᵐ p ∂law, forwardSwitchWait a p < ∞ := by
  filter_upwards [ae_poissonLineSwitchCount_Ioi_ne_zero a] with p hp
  rw [forwardSwitchWait,positiveMeasureArrival_lt_top_iff,
    Measure.map_apply (f := fun x : ℝ ↦ x-a) (measurable_id.sub_const a) measurableSet_Ioi]
  change (poissonLineSwitchObservation p).measure ((fun x : ℝ ↦ x-a) ⁻¹' Ioi 0) ≠ 0
  rw [show (fun x : ℝ ↦ x-a) ⁻¹' Ioi 0 = Ioi a from by ext x; exact sub_pos]
  exact hp

theorem ae_backwardSwitchWait_lt_top (a : ℝ) : ∀ᵐ p ∂law, backwardSwitchWait a p < ∞ := by
  filter_upwards [ae_poissonLineSwitchCount_Iio_ne_zero a] with p hp
  rw [backwardSwitchWait,positiveMeasureArrival_lt_top_iff,
    Measure.map_apply (f := fun x : ℝ ↦ a-x) (measurable_const.sub measurable_id) measurableSet_Ioi]
  change (poissonLineSwitchObservation p).measure ((fun x : ℝ ↦ a-x) ⁻¹' Ioi 0) ≠ 0
  rw [show (fun x : ℝ ↦ a-x) ⁻¹' Ioi 0 = Iio a from by ext x; exact sub_pos]
  exact hp

theorem ae_poissonLineSwitchCount_singleton_zero (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount {a} p = 0 := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count,
    ae_distinct_radialSpectralPoint_distances (a:ℂ)] with p hCount hInj
  have hNo : a ∉ nearestTieTimes (radialSpectralPoint p) := by
    rintro ⟨i,j,hij,_,he⟩
    exact hij (hInj he)
  rw [poissonLineSwitchCount,hCount,Measure.restrict_apply (measurableSet_singleton _)]
  have hEmpty : {a} ∩ nearestTieTimes (radialSpectralPoint p) = ∅ := by
    rw [singleton_inter_eq_empty.mpr hNo]
  rw [hEmpty,measure_empty]

theorem real_law_poissonLineSwitchCount_Ioo_zero {a b : ℝ} (hab : a ≤ b) :
    law.real {p | poissonLineSwitchCount (Ioo a b) p = 0} = nearestAtomDistanceProbability (b-a) := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [poissonLineSwitchCount,nearestAtomDistanceProbability_zero]
  · have he : law {p | poissonLineSwitchCount (Ioo a b) p = 0} =
        law {p | segmentNearestSwitchInteger (a:ℂ) (b:ℂ) p = 0} := by
      apply measure_congr
      filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger h] with p hp
      change (poissonLineSwitchCount (Ioo a b) p = 0) = _
      rw [hp,Nat.cast_eq_zero]
    rw [measureReal_def,he,← measureReal_def,real_segmentNearestSwitchInteger_zero,
      dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hab)]
    congr 1
    ring

theorem real_law_backward_forwardSwitchWait_survival (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    law.real {p | ENNReal.ofReal s ≤ backwardSwitchWait a p ∧ ENNReal.ofReal t ≤ forwardSwitchWait a p} =
      nearestAtomDistanceProbability (s+t) := by
  let A := Ioo (a-s) a
  let B := Ioo a (a+t)
  let C := Ioo (a-s) (a+t)
  have hUnion : A ∪ B = C \ {a} := by
    ext x
    change ((a-s < x ∧ x < a) ∨ (a < x ∧ x < a+t)) ↔ (a-s < x ∧ x < a+t) ∧ x ≠ a
    constructor
    · rintro (⟨hx,h⟩ | ⟨h,hx⟩)
      · exact ⟨⟨hx,by linarith⟩,h.ne⟩
      · exact ⟨⟨by linarith,hx⟩,h.ne'⟩
    · rintro ⟨⟨hL,hR⟩,hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hL,h⟩
      · exact Or.inr ⟨h,hR⟩
  have hAE : ∀ᵐ p ∂law, (ENNReal.ofReal s ≤ backwardSwitchWait a p ∧ ENNReal.ofReal t ≤ forwardSwitchWait a p) =
      (poissonLineSwitchCount C p = 0) := by
    filter_upwards [ae_poissonLineSwitchCount_singleton_zero a] with p hp
    apply propext
    rw [← not_lt,backwardSwitchWait_lt_ofReal_iff,← not_lt,forwardSwitchWait_lt_ofReal_iff,not_not,not_not]
    change ((poissonLineSwitchObservation p).measure A = 0 ∧ (poissonLineSwitchObservation p).measure B = 0) ↔
      (poissonLineSwitchObservation p).measure C = 0
    change (poissonLineSwitchObservation p).measure {a} = 0 at hp
    rw [← measure_union_null_iff, hUnion, measure_diff_null hp]
  have hEq : law {p | ENNReal.ofReal s ≤ backwardSwitchWait a p ∧ ENNReal.ofReal t ≤ forwardSwitchWait a p} =
      law {p | poissonLineSwitchCount C p = 0} := measure_congr hAE
  change (law {p | _ ∧ _}).toReal = _
  rw [hEq,← measureReal_def,real_law_poissonLineSwitchCount_Ioo_zero (by linarith : a-s ≤ a+t)]
  congr 1
  ring

end NHBandPoisson.PlanarPoissonSample
