module

public import NHBandPoisson.GinibreTransferFamilies
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Scanning one cut at a time partitions the path at the first
threshold crossing of each running interval. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {L : ℕ}
local notation "T" => GinibreLineInterval L
local notation "J" => Fin (L+1)
local notation "S" => (J × Finset T)

def ginibreGreedyIntervalStep (f : T → ℝ) (τ : ℝ) (r : J) (z : S) : S :=
  if h : z.1<r then
    let s : T := ⟨(z.1,r),h⟩
    if τ<f s then (r,insert s z.2) else z
  else z

def ginibreGreedyIntervalState (f : T → ℝ) (τ : ℝ) : ℕ → S
  | 0 => (0,∅)
  | m+1 =>
    let z := ginibreGreedyIntervalState f τ m
    if hr : m+1≤L then ginibreGreedyIntervalStep f τ ⟨m+1,Nat.lt_succ_of_le hr⟩ z else z

theorem ginibreLineIntervalSites_disjoint_of_end_le_left {a b : T} (h : a.val.2≤b.val.1) :
    Disjoint (ginibreLineIntervalSites a) (ginibreLineIntervalSites b) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  have h₁ := (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp ha)).2
  have h₂ := (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hb)).1
  have hh : a.val.2.val ≤ b.val.1.val := h
  exact (not_lt_of_ge (hh.trans h₂)) h₁

structure GinibreGreedyIntervalInvariant (f : T → ℝ) (τ : ℝ) (m : ℕ) (z : S) : Prop where
  last_le : z.1.val≤m
  ends_le : ∀ s∈z.2, s.val.2≤z.1
  covers : ∀ i : Fin L, i.val<z.1.val → ∃ s∈z.2, i∈ginibreLineIntervalSites s
  disjoint : (z.2:Set T).PairwiseDisjoint ginibreLineIntervalSites
  crosses : ∀ s∈z.2, τ<f s
  before_crossing : ∀ s∈z.2, ∀ t : T, t.val.1=s.val.1 → t.val.2<s.val.2 → f t≤τ
  unfinished : ∀ t : T, t.val.1=z.1 → t.val.2.val≤m → f t≤τ

theorem ginibreGreedyIntervalState_invariant (f : T → ℝ) (τ : ℝ) (m : ℕ) (hm : m≤L) :
    GinibreGreedyIntervalInvariant f τ m (ginibreGreedyIntervalState f τ m) := by
  induction m with
  | zero =>
    refine ⟨by simp [ginibreGreedyIntervalState],by simp [ginibreGreedyIntervalState],
      by simp [ginibreGreedyIntervalState],by simp [ginibreGreedyIntervalState],
      by simp [ginibreGreedyIntervalState],by simp [ginibreGreedyIntervalState],?_⟩
    intro t ht hl
    have h₀ : t.val.1.val=0 := congrArg Fin.val ht
    have h₁ : t.val.1.val<t.val.2.val := t.property
    omega
  | succ m ih =>
    let z := ginibreGreedyIntervalState f τ m
    let r : J := ⟨m+1,Nat.lt_succ_of_le hm⟩
    have hz : GinibreGreedyIntervalInvariant f τ m z := ih (Nat.le_of_succ_le hm)
    have hr : z.1<r := Nat.lt_succ_of_le hz.last_le
    let b : T := ⟨(z.1,r),hr⟩
    have hStep : ginibreGreedyIntervalState f τ (m+1) =
        if τ<f b then (r,insert b z.2) else z := by
      rw [ginibreGreedyIntervalState,dite_eq_left hm]
      change ginibreGreedyIntervalStep f τ r z=_
      unfold ginibreGreedyIntervalStep
      rw [dite_eq_left hr]
    rw [hStep]
    by_cases hBad : τ<f b
    · rw [ite_eq_left hBad]
      have hOld (a : T) (ha : a∈z.2) : a.val.2≤b.val.1 := hz.ends_le a ha
      refine ⟨le_rfl,?_,?_,?_,?_,?_,?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        · exact (hOld a ha).trans hr.le
      · intro i hi
        by_cases hu : i.val<z.1.val
        · obtain ⟨a,ha,hi⟩ := hz.covers i hu
          exact ⟨a,Finset.mem_insert_of_mem ha,hi⟩
        · exact ⟨b,Finset.mem_insert_self _ _,mem_ginibreCutInterval.mpr
            (Finset.mem_Ico.mpr ⟨le_of_not_gt hu,hi⟩)⟩
      · intro a ha c hc hne
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
          rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (hne rfl).elim
        · exact (ginibreLineIntervalSites_disjoint_of_end_le_left (hOld c hc)).symm
        · exact ginibreLineIntervalSites_disjoint_of_end_le_left (hOld a ha)
        · exact hz.disjoint ha hc hne
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hBad
        · exact hz.crosses a ha
      · intro a ha t hLeft hEnd
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hz.unfinished t hLeft (Nat.le_of_lt_succ hEnd)
        · exact hz.before_crossing a ha t hLeft hEnd
      · intro t ht hu
        have h₁ : t.val.1.val<t.val.2.val := t.property
        have h₂ : t.val.1.val=m+1 := congrArg Fin.val ht
        omega
    · rw [ite_eq_right hBad]
      refine ⟨hz.last_le.trans (Nat.le_succ _),hz.ends_le,hz.covers,hz.disjoint,hz.crosses,
        hz.before_crossing,?_⟩
      intro t ht hu
      rcases lt_or_eq_of_le hu with hp | he
      · exact hz.unfinished t ht (Nat.le_of_lt_succ hp)
      · have heq : t=b := Subtype.ext (Prod.ext ht (Fin.ext he))
        rw [heq]
        exact le_of_not_gt hBad

def ginibreGreedyIntervalPartition (f : T → ℝ) (τ : ℝ) : Finset T :=
  let z := ginibreGreedyIntervalState f τ L
  if h : z.1<Fin.last L then insert ⟨(z.1,Fin.last L),h⟩ z.2 else z.2

def ginibreGreedyIntervalCount (f : T → ℝ) (τ : ℝ) : ℕ :=
  (ginibreGreedyIntervalPartition f τ).card

theorem ginibreGreedyIntervalPartition_spec (f : T → ℝ) (τ : ℝ) :
    let ss := ginibreGreedyIntervalPartition f τ
    (ss:Set T).PairwiseDisjoint ginibreLineIntervalSites ∧
      (∀ i : Fin L, ∃ s∈ss, i∈ginibreLineIntervalSites s) ∧
      (∀ s∈ss, ∀ t : T, t.val.1=s.val.1 → t.val.2<s.val.2 → f t≤τ) := by
  let z := ginibreGreedyIntervalState f τ L
  have hz := ginibreGreedyIntervalState_invariant f τ L le_rfl
  dsimp only
  have hPart : ginibreGreedyIntervalPartition f τ =
      if h : z.1<Fin.last L then insert ⟨(z.1,Fin.last L),h⟩ z.2 else z.2 := rfl
  rw [hPart]
  by_cases h : z.1<Fin.last L
  · rw [dite_eq_left h]
    let b : T := ⟨(z.1,Fin.last L),h⟩
    refine ⟨?_,?_,?_⟩
    · intro a ha c hc hne
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (hne rfl).elim
      · exact (ginibreLineIntervalSites_disjoint_of_end_le_left (hz.ends_le c hc)).symm
      · exact ginibreLineIntervalSites_disjoint_of_end_le_left (hz.ends_le a ha)
      · exact hz.disjoint ha hc hne
    · intro i
      by_cases hi : i.val<z.1.val
      · obtain ⟨a,ha,hi⟩ := hz.covers i hi
        exact ⟨a,Finset.mem_insert_of_mem ha,hi⟩
      · exact ⟨b,Finset.mem_insert_self _ _,mem_ginibreCutInterval.mpr
          (Finset.mem_Ico.mpr ⟨le_of_not_gt hi,i.isLt⟩)⟩
    · intro a ha t ht hu
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hz.unfinished t ht (Nat.le_of_lt_succ t.val.2.isLt)
      · exact hz.before_crossing a ha t ht hu
  · rw [dite_eq_right h]
    have he : z.1=Fin.last L := le_antisymm (Fin.le_last _) (le_of_not_gt h)
    refine ⟨hz.disjoint,?_,hz.before_crossing⟩
    intro i
    apply hz.covers i
    rw [he]
    exact i.isLt

theorem ginibreGreedyIntervalCount_gt_imp_logMaximum (f : T → ℝ) (τ : ℝ) (j : ℕ)
    (hj : j<ginibreGreedyIntervalCount f τ) :
    (j:ℝ)*τ≤ginibreDisjointIntervalSumMaximum j f := by
  let z := ginibreGreedyIntervalState f τ L
  have hz := ginibreGreedyIntervalState_invariant f τ L le_rfl
  have hCard : ginibreGreedyIntervalCount f τ≤z.2.card+1 := by
    unfold ginibreGreedyIntervalCount ginibreGreedyIntervalPartition
    change (if h : z.1<Fin.last L then insert (⟨(z.1,Fin.last L),h⟩:T) z.2 else z.2).card≤_
    split
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  obtain ⟨ss,hSub,hJ⟩ := Finset.exists_subset_card_eq (show j≤z.2.card by omega)
  have hss : ss∈ginibreDisjointLineIntervalFamilies L j :=
    mem_ginibreDisjointLineIntervalFamilies.mpr
      ⟨hJ.le,fun _ ha _ hb hn ↦ hz.disjoint (hSub ha) (hSub hb) hn⟩
  refine le_trans ?_ (sum_le_ginibreDisjointIntervalSumMaximum f ss hss)
  calc
    (j:ℝ)*τ = ∑ _∈ss, τ := by simp [hJ,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦ (hz.crosses i (hSub hi)).le

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → GinibreLineInterval L → ℝ}

theorem measurableSet_ginibreGreedyIntervalState_fiber
    (hf : ∀ s, Measurable (fun x ↦ f x s)) (τ : ℝ) (m : ℕ) (a : S) :
    MeasurableSet {x | ginibreGreedyIntervalState (f x) τ m=a} := by
  induction m generalizing a with
  | zero =>
    simp only [ginibreGreedyIntervalState]
    exact MeasurableSet.const _
  | succ m ih =>
    by_cases hm : m+1≤L
    · let r : J := ⟨m+1,Nat.lt_succ_of_le hm⟩
      let z (x : Ω) := ginibreGreedyIntervalState (f x) τ m
      have he : {x | ginibreGreedyIntervalState (f x) τ (m+1)=a} =
          ⋃ b : S, ({x | z x=b} ∩ {x | ginibreGreedyIntervalStep (f x) τ r b=a}) := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,ginibreGreedyIntervalState,
          dite_eq_left hm]
        constructor
        · intro h
          exact ⟨z x,rfl,h⟩
        · rintro ⟨b,hb,h⟩
          change ginibreGreedyIntervalStep (f x) τ r (z x)=a
          rw [hb]
          exact h
      rw [he]
      apply MeasurableSet.iUnion
      intro b
      apply (ih b).inter
      by_cases h : b.1<r
      · let s : T := ⟨(b.1,r),h⟩
        let D := {x : Ω | τ<f x s}
        have hD : MeasurableSet D := measurableSet_lt measurable_const (hf s)
        have hh : {x : Ω | ginibreGreedyIntervalStep (f x) τ r b=a} =
            (D ∩ {x : Ω | (r,insert s b.2)=a}) ∪ (Dᶜ ∩ {x : Ω | b=a}) := by
          ext x
          simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
          rw [show ginibreGreedyIntervalStep (f x) τ r b =
              if τ<f x s then (r,insert s b.2) else b by
            unfold ginibreGreedyIntervalStep
            rw [dite_eq_left h]]
          change (if τ<f x s then (r,insert s b.2) else b)=a ↔
            (τ<f x s ∧ (r,insert s b.2)=a) ∨ (¬τ<f x s ∧ b=a)
          by_cases hBad : τ<f x s <;> simp [hBad]
        rw [hh]
        exact (hD.inter (MeasurableSet.const _)).union (hD.compl.inter (MeasurableSet.const _))
      · simp only [ginibreGreedyIntervalStep,dite_eq_right h]
        exact MeasurableSet.const _
    · simp only [ginibreGreedyIntervalState,dite_eq_right hm]
      exact ih a

theorem measurable_ginibreGreedyIntervalCount (hf : ∀ s, Measurable (fun x ↦ f x s)) (τ : ℝ) :
    Measurable (fun x ↦ ginibreGreedyIntervalCount (f x) τ) := by
  let c (b : S) := (if h : b.1<Fin.last L then insert (⟨(b.1,Fin.last L),h⟩:T) b.2 else b.2).card
  apply measurable_to_countable'
  intro j
  change MeasurableSet {x | c (ginibreGreedyIntervalState (f x) τ L)=j}
  rw [show {x | c (ginibreGreedyIntervalState (f x) τ L)=j} =
      ⋃ b : S, ({x | ginibreGreedyIntervalState (f x) τ L=b} ∩ {x : Ω | c b=j}) by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨_,rfl,h⟩
    · rintro ⟨b,hb,h⟩
      exact hb.symm ▸ h]
  exact MeasurableSet.iUnion fun b ↦ (measurableSet_ginibreGreedyIntervalState_fiber hf τ L b).inter
    (MeasurableSet.const _)

end Measurability

end NHBandPoisson
