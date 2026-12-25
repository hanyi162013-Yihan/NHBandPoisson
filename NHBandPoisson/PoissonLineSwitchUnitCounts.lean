module

public import NHBandPoisson.PoissonLineSwitchSeparation
public import NHBandPoisson.PoissonSegmentSwitchTail

/-! Unit-interval counts have a common law and a uniform exponential
tail. The same counts add up to the switch count on any integer segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_poissonLineSwitchCount_Ioo_translate (a r : ℝ) :
    law.map (poissonLineSwitchCount (Ioo a (a+r))) =
      law.map (poissonLineSwitchCount (Ioo 0 r)) := by
  let F (q : LocallyFiniteBorelObservation ℝ) := q.measure (Ioo 0 r)
  have hF : Measurable F :=
    (Measure.measurable_coe measurableSet_Ioo).comp LocallyFiniteBorelObservation.measurable_measure
  have he : poissonLineSwitchCount (Ioo a (a+r)) = F ∘ translateLineSwitchObservation a ∘ poissonLineSwitchObservation := by
    funext p
    change (poissonLineSwitchObservation p).measure (Ioo a (a+r)) =
      ((poissonLineSwitchObservation p).measure.map (fun t ↦ t-a)) (Ioo 0 r)
    have ha : Measurable (fun t : ℝ ↦ t-a) := measurable_id.sub_const a
    rw [Measure.map_apply ha measurableSet_Ioo]
    congr 1
    ext t
    change (a < t ∧ t < a+r) ↔ (0 < t-a ∧ t-a < r)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he,← Measure.map_map hF ((measurable_translateLineSwitchObservation a).comp measurable_poissonLineSwitchObservation),
    ← Measure.map_map (measurable_translateLineSwitchObservation a) measurable_poissonLineSwitchObservation,
    map_law_translateLineSwitchObservation,Measure.map_map hF measurable_poissonLineSwitchObservation]
  rfl

def poissonUnitSwitchCount (a : ℝ) (p : State) : ℕ :=
  ⌊(poissonLineSwitchCount (Ioo a (a+1)) p).toReal⌋₊

theorem measurable_poissonUnitSwitchCount (a : ℝ) : Measurable (poissonUnitSwitchCount a) :=
  Nat.measurable_floor.comp (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal

theorem ae_poissonUnitSwitchCount_eq_segmentNearestSwitchInteger (a : ℝ) :
    ∀ᵐ p ∂law, poissonUnitSwitchCount a p = segmentNearestSwitchInteger (a : ℂ) ((a+1 : ℝ) : ℂ) p := by
  filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger (show a < a+1 by linarith)]
    with p hp
  simp [poissonUnitSwitchCount,hp]

theorem map_law_poissonUnitSwitchCount (a : ℝ) :
    law.map (poissonUnitSwitchCount a) = law.map (segmentNearestSwitchInteger 0 1) := by
  let F (x : ℝ≥0∞) := ⌊x.toReal⌋₊
  have hF : Measurable F := Nat.measurable_floor.comp ENNReal.measurable_toReal
  calc
    _ = (law.map (poissonLineSwitchCount (Ioo a (a+1)))).map F := by
      rw [Measure.map_map hF (measurable_poissonLineSwitchCount measurableSet_Ioo)]
      rfl
    _ = law.map (poissonUnitSwitchCount 0) := by
      rw [map_law_poissonLineSwitchCount_Ioo_translate,Measure.map_map hF
        (measurable_poissonLineSwitchCount measurableSet_Ioo)]
      change law.map (F ∘ poissonLineSwitchCount (Ioo 0 1)) =
        law.map (F ∘ poissonLineSwitchCount (Ioo 0 (0+1)))
      rw [zero_add]
    _ = _ := Measure.map_congr ((ae_poissonUnitSwitchCount_eq_segmentNearestSwitchInteger 0).mono
      fun _ h ↦ by simpa only [zero_add,Complex.ofReal_zero,Complex.ofReal_one] using h)

theorem integral_poissonUnitSwitchCount (a : ℝ) :
    (∫ p, (poissonUnitSwitchCount a p : ℝ) ∂law) = 4/Real.pi := by
  have h : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  rw [← integral_map (measurable_poissonUnitSwitchCount a).aemeasurable h.aestronglyMeasurable,
    map_law_poissonUnitSwitchCount,
    integral_map (measurable_segmentNearestSwitchInteger 0 1).aemeasurable h.aestronglyMeasurable,
    integral_segmentNearestSwitchInteger,dist_zero_left,norm_one,mul_one]

theorem real_poissonUnitSwitchCount_ge_le_exponential (a : ℝ) (k : ℕ) (hk : 64*Real.pi ≤ k+1) :
    law.real {p | k < poissonUnitSwitchCount a p} ≤ Real.exp (-((k+1:ℕ):ℝ)/16) + Real.exp (-((k+1:ℕ):ℝ)/2) := by
  have hEq : law {p | k < poissonUnitSwitchCount a p} = law {p | k < segmentNearestSwitchInteger 0 1 p} := by
    change law (poissonUnitSwitchCount a ⁻¹' Ioi k) = law (segmentNearestSwitchInteger 0 1 ⁻¹' Ioi k)
    rw [← Measure.map_apply (measurable_poissonUnitSwitchCount a) (MeasurableSet.of_discrete),
      map_law_poissonUnitSwitchCount,
      Measure.map_apply (measurable_segmentNearestSwitchInteger 0 1) MeasurableSet.of_discrete]
  rw [measureReal_def,hEq,← measureReal_def]
  have hK : 64*Real.pi*(1:ℝ)^2 ≤ ((k+1:ℕ):ℝ) := by
    simpa only [one_pow,mul_one,Nat.cast_add,Nat.cast_one] using hk
  have hSub : {p | k < segmentNearestSwitchInteger 0 1 p} ⊆ {p | k ≤ segmentNearestSwitchInteger 0 1 p} :=
    fun _ hp ↦ Nat.le_of_lt hp
  exact (measureReal_mono hSub).trans (by simpa only [Complex.ofReal_one] using
    real_segmentNearestSwitchInteger_ge_le_exponential (r := 1) zero_le_one k hK)

end NHBandPoisson.PlanarPoissonSample
