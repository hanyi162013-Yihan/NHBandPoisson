module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A uniform coordinate accepts a prescribed fraction of each
label fiber. The same coordinate can be used for a sequence of
such selections. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

scoped instance sumMeasurableSingletonClass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton := by
    intro p
    cases p with
    | inl a => simpa only [image_singleton] using (measurableSet_singleton a).inl_image
    | inr b => simpa only [image_singleton] using (measurableSet_singleton b).inr_image

open scoped NHBandPoisson

def openUnitUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure openUnitUniform :=
  ⟨by rw [openUnitUniform,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]⟩

theorem openUnitUniform_Ioo {w : ℝ} (hw : w ≤ 1) :
    openUnitUniform (Ioo 0 w) = ENNReal.ofReal w := by
  rw [openUnitUniform,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hw),Real.volume_Ioo,sub_zero]

theorem ae_mem_openUnitUniform : ∀ᵐ u ∂openUnitUniform, u ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

/-- Convert a label to its value in a chosen finite subset. -/
def labelInFinset {K : Type*} (T : Finset K) (k : K) : Fin 1 ⊕ ↥T := by
  classical
  exact if h : k ∈ T then Sum.inr ⟨k,h⟩ else Sum.inl 0

theorem labelInFinset_eq_inr_iff {K : Type*} (T : Finset K) (k : K) (i : ↥T) :
    labelInFinset T k = Sum.inr i ↔ k = i.val := by
  by_cases h : k ∈ T
  · simp [labelInFinset,h,Subtype.ext_iff]
  · simp only [labelInFinset,dite_eq_right h,reduceCtorEq,false_iff]
    exact fun he ↦ h (he.symm ▸ i.property)

/-- Select labels in the finite set when the common uniform
coordinate is in the interval assigned to that label. -/
def uniformSelectedLabel {Ω K : Type*} (T : Finset K) (g : Ω → K)
    (w : K → ℝ) (p : Ω × ℝ) : Fin 1 ⊕ ↥T :=
  if p.2 ∈ Ioo 0 (w (g p.1)) then labelInFinset T (g p.1) else Sum.inl 0

theorem uniformSelectedLabel_eq_inr_iff {Ω K : Type*} (T : Finset K)
    (g : Ω → K) (w : K → ℝ) (p : Ω × ℝ) (i : ↥T) :
    uniformSelectedLabel T g w p = Sum.inr i ↔ g p.1 = i.val ∧ p.2 ∈ Ioo 0 (w i.val) := by
  unfold uniformSelectedLabel
  split_ifs with h
  · rw [labelInFinset_eq_inr_iff]
    exact ⟨fun he ↦ ⟨he,he ▸ h⟩,And.left⟩
  · simp only [false_iff]
    rintro ⟨he,hi⟩
    exact h (he.symm ▸ hi)

theorem measurable_uniformSelectedLabel {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] (T : Finset K) {g : Ω → K}
    (hg : Measurable g) (w : K → ℝ) :
    Measurable (uniformSelectedLabel T g w) := by
  have hG : Measurable (fun p : Ω × ℝ ↦ g p.1) := hg.comp measurable_fst
  have hW : Measurable (fun p : Ω × ℝ ↦ w (g p.1)) :=
    (Measurable.of_discrete : Measurable w).comp hG
  exact Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd hW))
    ((Measurable.of_discrete : Measurable (labelInFinset T)).comp hG) measurable_const

theorem map_uniformSelectedLabel_inr {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Finset K) {g : Ω → K} (hg : Measurable g)
    (w : K → ℝ) (i : ↥T) (hw : w i.val ≤ 1) :
    ((ν.prod openUnitUniform).map (uniformSelectedLabel T g w)) {Sum.inr i} =
      ν (g ⁻¹' {i.val}) * ENNReal.ofReal (w i.val) := by
  rw [Measure.map_apply (measurable_uniformSelectedLabel T hg w) (measurableSet_singleton _)]
  have he : uniformSelectedLabel T g w ⁻¹' {Sum.inr i} = (g ⁻¹' {i.val}) ×ˢ Ioo 0 (w i.val) := by
    ext p
    exact uniformSelectedLabel_eq_inr_iff T g w p i
  rw [he,Measure.prod_prod,openUnitUniform_Ioo hw]

/-- Fraction of the target fiber assigned to the common mass. -/
def matchedLabelThreshold (a b : ℝ≥0∞) : ℝ := (min a b / b).toReal

private theorem matchedLabelRatio_le_one (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    min a b / b ≤ 1 := by
  by_cases hz : b = 0
  · simp [hz]
  calc
    _ ≤ b/b := by rw [div_eq_mul_inv,div_eq_mul_inv]; gcongr; exact min_le_right _ _
    _ = 1 := ENNReal.div_self hz hb

theorem matchedLabelThreshold_le_one (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    matchedLabelThreshold a b ≤ 1 := by
  rw [matchedLabelThreshold,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (matchedLabelRatio_le_one a hb)

theorem mul_ofReal_matchedLabelThreshold (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    b * ENNReal.ofReal (matchedLabelThreshold a b) = min a b := by
  by_cases hz : b = 0
  · simp [hz]
  rw [matchedLabelThreshold,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (matchedLabelRatio_le_one a hb)),
    div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel hz hb,mul_one]

theorem ne_zero_of_matchedLabelThreshold_pos {a b : ℝ≥0∞} (h : 0 < matchedLabelThreshold a b) :
    a ≠ 0 := by
  intro ha
  simp [matchedLabelThreshold,ha] at h

end NHBandPoisson
