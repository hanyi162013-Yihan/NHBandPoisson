module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Counting the image of a measurable countable family counts each
location once even if several labels map to it. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private def distinctImageLabels {I Y : Type*} [Encodable I] (E : Set I) (F : I → Y) : Set I :=
  {i | i ∈ E ∧ ∀ j : I, Encodable.encode j < Encodable.encode i → j ∈ E → F j ≠ F i}

private theorem bijOn_distinctImageLabels {I Y : Type*} [Encodable I] (E : Set I) (F : I → Y) :
    BijOn F (distinctImageLabels E F) (F '' E) := by
  refine ⟨fun i h ↦ ⟨i,h.1,rfl⟩,?_,?_⟩
  · intro i hi j hj he
    apply Encodable.encode_injective
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact hj.2 i hl hi.1 he
    · exact hi.2 j hl hj.1 he.symm
  · rintro t ⟨i,hi,he⟩
    classical
    let P (k : ℕ) := ∃ j ∈ E, F j = t ∧ Encodable.encode j = k
    have hP : ∃ k, P k := ⟨Encodable.encode i,i,hi,he,rfl⟩
    obtain ⟨j,hj,hT,hCode⟩ := Nat.find_spec hP
    refine ⟨j,⟨hj,?_⟩,hT⟩
    intro v hv hV hEq
    exact hv.not_ge (hCode.trans_le
      (Nat.find_min' hP (show P (Encodable.encode v) from ⟨v,hV,hEq.trans hT,rfl⟩)))

private theorem measurableSet_mem_distinctImageLabels {Ω I Y : Type*} [MeasurableSpace Ω]
    [Encodable I] [MeasurableSpace Y] [MeasurableEq Y]
    {E : Ω → Set I} {F : Ω → I → Y} (hE : ∀ i, MeasurableSet {p | i ∈ E p})
    (hF : ∀ i, Measurable (fun p ↦ F p i)) (i : I) :
    MeasurableSet {p | i ∈ distinctImageLabels (E p) (F p)} := by
  let A (j : I) := {p : Ω | Encodable.encode j < Encodable.encode i} ∩ {p | j ∈ E p} ∩ {p | F p j = F p i}
  have hA (j : I) : MeasurableSet (A j) := by
    have hC : MeasurableSet {p : Ω | Encodable.encode j < Encodable.encode i} := by
      by_cases h : Encodable.encode j < Encodable.encode i <;> simp [h]
    exact (hC.inter (hE j)).inter (measurableSet_eq_fun (hF j) (hF i))
  have hEq : {p | i ∈ distinctImageLabels (E p) (F p)} = {p | i ∈ E p} ∩ ⋂ j, (A j)ᶜ := by
    ext p
    simp only [distinctImageLabels,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,A]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by tauto
  rw [hEq]
  exact (hE i).inter (MeasurableSet.iInter fun j ↦ (hA j).compl)

private theorem count_restrict_image_apply {I Y : Type*} [Encodable I]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (E : Set I) (F : I → Y) {B : Set Y} (hB : MeasurableSet B) :
    Measure.count.restrict (F '' E) B = ∑' i, (distinctImageLabels E F ∩ F ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
  let A := distinctImageLabels E F ∩ F ⁻¹' B
  have h := bijOn_distinctImageLabels E F
  have hBij : BijOn F A (B ∩ F '' E) := by
    refine ⟨fun i hi ↦ ⟨hi.2,h.mapsTo hi.1⟩,h.injOn.mono inter_subset_left,?_⟩
    intro t ht
    obtain ⟨i,hi,hEq⟩ := h.surjOn ht.2
    exact ⟨i,⟨hi,show F i ∈ B from hEq.symm ▸ ht.1⟩,hEq⟩
  rw [Measure.restrict_apply hB,Measure.count_apply (hB.inter ((Set.to_countable E).image F).measurableSet)]
  change ((B ∩ F '' E).encard : ℝ≥0∞) = ∑' i, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) i
  rw [← tsum_subtype A (fun _ ↦ (1 : ℝ≥0∞)),ENNReal.tsum_set_one,encard_congr hBij.equiv]

theorem measurable_count_restrict_labelImage {Ω I Y : Type*} [MeasurableSpace Ω] [Encodable I]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableEq Y]
    {E : Ω → Set I} {F : Ω → I → Y} (hE : ∀ i, MeasurableSet {p | i ∈ E p})
    (hF : ∀ i, Measurable (fun p ↦ F p i)) :
    Measurable (fun p ↦ Measure.count.restrict (F p '' E p)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hEq (p : Ω) (i : I) :
      (distinctImageLabels (E p) (F p) ∩ F p ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) i =
        ({q | i ∈ distinctImageLabels (E q) (F q)} ∩ (fun q ↦ F q i) ⁻¹' B).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p := by
    by_cases hp : i ∈ distinctImageLabels (E p) (F p) ∩ F p ⁻¹' B
    · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ _ from hp)]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ _ from hp)]
  simp_rw [count_restrict_image_apply _ _ hB,hEq]
  exact Measurable.tsum fun i ↦ measurable_const.indicator
    ((measurableSet_mem_distinctImageLabels hE hF i).inter (hF i hB))

end NHBandPoisson
