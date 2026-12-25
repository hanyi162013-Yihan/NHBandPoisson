module

public import NHBandPoisson.FiniteProperSwitchTimes
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! The switch times form a measurable random counting measure.
A single ordered pair is retained for each distinct time. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def segmentDistinctTiePairs {I : Type*} [LinearOrder I] [Encodable I] (x : I → ℂ) (r : ℝ) :
    Set (I × I) :=
  {ij | ij ∈ segmentProperTiePairs x r ∧ ∀ u : I × I,
    Encodable.encode u < Encodable.encode ij → u ∈ segmentProperTiePairs x r →
      segmentPairTime x u ≠ segmentPairTime x ij}

theorem bijOn_segmentDistinctTiePairs {I : Type*} [LinearOrder I] [Encodable I] (x : I → ℂ) (r : ℝ) :
    BijOn (segmentPairTime x) (segmentDistinctTiePairs x r)
      (segmentPairTime x '' segmentProperTiePairs x r) := by
  refine ⟨fun ij h ↦ ⟨ij,h.1,rfl⟩,?_,?_⟩
  · intro ij h₀ kl h₁ he
    apply Encodable.encode_injective
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact h₁.2 ij hl h₀.1 he
    · exact h₀.2 kl hl h₁.1 he.symm
  · rintro t ⟨ij,hij,he⟩
    classical
    let P (k : ℕ) := ∃ u ∈ segmentProperTiePairs x r, segmentPairTime x u = t ∧ Encodable.encode u = k
    have hP : ∃ k, P k := ⟨Encodable.encode ij,ij,hij,he,rfl⟩
    obtain ⟨u,hu,hT,hCode⟩ := Nat.find_spec hP
    refine ⟨u,⟨hu,?_⟩,hT⟩
    intro v hv hV hEq
    have hMin := Nat.find_min' hP (show P (Encodable.encode v) from ⟨v,hV,hEq.trans hT,rfl⟩)
    exact hv.not_ge (hCode.trans_le hMin)

theorem measurableSet_mem_segmentDistinctTiePairs {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) (ij : I × I) :
    MeasurableSet {p | ij ∈ segmentDistinctTiePairs (X p) r} := by
  let E (u : I × I) := {p | u ∈ segmentProperTiePairs (X p) r}
  let F (u : I × I) (p : Ω) := segmentPairTime (X p) u
  have hE (u : I × I) := measurableSet_mem_segmentProperTiePairs hX r u
  have hF (u : I × I) := measurable_segmentPairTime hX u
  let A (u : I × I) := {p : Ω | Encodable.encode u < Encodable.encode ij} ∩ E u ∩ {p | F u p = F ij p}
  have hA (u : I × I) : MeasurableSet (A u) := by
    have hC : MeasurableSet {p : Ω | Encodable.encode u < Encodable.encode ij} := by
      by_cases h : Encodable.encode u < Encodable.encode ij <;> simp [h]
    exact (hC.inter (hE u)).inter (measurableSet_eq_fun (hF u) (hF ij))
  have hEq : {p | ij ∈ segmentDistinctTiePairs (X p) r} = E ij ∩ ⋂ u, (A u)ᶜ := by
    ext p
    simp only [segmentDistinctTiePairs,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,E,A,F]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by tauto
  rw [hEq]
  exact (hE ij).inter (MeasurableSet.iInter fun u ↦ (hA u).compl)

def segmentSwitchCountingMeasure {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ) : Measure ℝ :=
  Measure.count.restrict (segmentPairTime x '' segmentProperTiePairs x r)

theorem segmentSwitchCountingMeasure_apply {I : Type*} [LinearOrder I] [Encodable I]
    (x : I → ℂ) (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    segmentSwitchCountingMeasure x r B = ∑' ij : I × I,
      (segmentDistinctTiePairs x r ∩ segmentPairTime x ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ij := by
  let K := segmentPairTime x '' segmentProperTiePairs x r
  let A := segmentDistinctTiePairs x r ∩ segmentPairTime x ⁻¹' B
  have hK : K.Countable := (Set.to_countable (segmentProperTiePairs x r)).image _
  have h := bijOn_segmentDistinctTiePairs x r
  have hBij : BijOn (segmentPairTime x) A (B ∩ K) := by
    refine ⟨fun p hp ↦ ⟨hp.2,h.mapsTo hp.1⟩,h.injOn.mono inter_subset_left,?_⟩
    intro t ht
    obtain ⟨p,hp,hEq⟩ := h.surjOn ht.2
    refine ⟨p,⟨hp,?_⟩,hEq⟩
    change segmentPairTime x p ∈ B
    rw [hEq]
    exact ht.1
  change Measure.count.restrict K B = _
  rw [Measure.restrict_apply hB,Measure.count_apply (hB.inter hK.measurableSet)]
  change ((B ∩ K).encard : ℝ≥0∞) = ∑' ij, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ij
  rw [← tsum_subtype A (fun _ ↦ (1 : ℝ≥0∞)),ENNReal.tsum_set_one,encard_congr hBij.equiv]

theorem measurable_segmentSwitchCountingMeasure {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    Measurable (fun p ↦ segmentSwitchCountingMeasure (X p) r) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hEq (p : Ω) (ij : I × I) :
      (segmentDistinctTiePairs (X p) r ∩ segmentPairTime (X p) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ij =
        ({q | ij ∈ segmentDistinctTiePairs (X q) r} ∩ (fun q ↦ segmentPairTime (X q) ij) ⁻¹' B).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p := by
    by_cases hp : ij ∈ segmentDistinctTiePairs (X p) r ∩ segmentPairTime (X p) ⁻¹' B
    · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ _ from hp)]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ _ from hp)]
  simp_rw [segmentSwitchCountingMeasure_apply _ _ hB,hEq]
  exact Measurable.tsum fun ij ↦ measurable_const.indicator
    ((measurableSet_mem_segmentDistinctTiePairs hX r ij).inter (measurable_segmentPairTime hX ij hB))

def finiteOrZeroMeasure {X : Type*} [MeasurableSpace X] (M : Measure X) : FiniteMeasure X := by
  classical
  exact if h : IsFiniteMeasure M then ⟨M,h⟩ else 0

theorem measurable_finiteOrZeroMeasure {X : Type*} [MeasurableSpace X] :
    Measurable (finiteOrZeroMeasure : Measure X → FiniteMeasure X) := by
  apply Measurable.subtype_mk
  change Measurable (fun M : Measure X ↦ ((finiteOrZeroMeasure M : FiniteMeasure X) : Measure X))
  have hEq (M : Measure X) : (finiteOrZeroMeasure M : Measure X) =
      ({N : Measure X | IsFiniteMeasure N}).indicator id M := by
    by_cases h : IsFiniteMeasure M <;> simp [finiteOrZeroMeasure,h]
  simp_rw [hEq]
  exact measurable_id.indicator FiniteMeasure.measurableSet_isFiniteMeasure

theorem finiteOrZeroMeasure_coe {X : Type*} [MeasurableSpace X]
    (M : Measure X) [h : IsFiniteMeasure M] : (finiteOrZeroMeasure M : Measure X) = M := by
  have hEq : finiteOrZeroMeasure M = ⟨M,h⟩ := by
    unfold finiteOrZeroMeasure
    exact dite_eq_left h
  exact congrArg (fun ν : FiniteMeasure X ↦ (ν : Measure X)) hEq

def segmentSwitchFiniteMeasure {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ) : FiniteMeasure ℝ :=
  finiteOrZeroMeasure (segmentSwitchCountingMeasure x r)

theorem measurable_segmentSwitchFiniteMeasure {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    Measurable (fun p ↦ segmentSwitchFiniteMeasure (X p) r) :=
  measurable_finiteOrZeroMeasure.comp (measurable_segmentSwitchCountingMeasure hX r)

theorem segmentSwitchFiniteMeasure_coe_of_finite_image {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ)
    (hFin : (segmentPairTime x '' segmentProperTiePairs x r).Finite) :
    (segmentSwitchFiniteMeasure x r : Measure ℝ) =
      Measure.count.restrict (segmentPairTime x '' segmentProperTiePairs x r) := by
  have h : IsFiniteMeasure (segmentSwitchCountingMeasure x r) := ⟨by
    rw [segmentSwitchCountingMeasure,Measure.restrict_apply_univ,Measure.count_apply_finite _ hFin]
    exact ENNReal.natCast_lt_top _⟩
  change ((finiteOrZeroMeasure (segmentSwitchCountingMeasure x r)) : Measure ℝ) =
      segmentSwitchCountingMeasure x r
  exact finiteOrZeroMeasure_coe _

end NHBandPoisson
