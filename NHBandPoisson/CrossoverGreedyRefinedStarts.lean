module

public import NHBandPoisson.CrossoverVolterraStateSpace

/-! Intersecting the greedy intervals with deterministic slices gives
a monotone start map with short intervals and a controlled cut count. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

variable {L : ℕ}
local notation "J" => Fin L
local notation "T" => GinibreLineInterval L

theorem ginibreGreedySiteInterval_eq_of_mem (f : T → ℝ) (τ : ℝ) (i : J)
    (s : {a // a∈ginibreGreedyIntervalPartition f τ}) (hi : i∈ginibreLineIntervalSites s.val) :
    ginibreGreedySiteInterval f τ i=s := by
  apply Subtype.ext
  by_contra h
  have hd := (ginibreGreedyIntervalPartition_spec f τ).1
    (ginibreGreedySiteInterval f τ i).property s.property h
  exact Finset.disjoint_left.mp hd (ginibreGreedySiteInterval_mem f τ i) hi

def ginibreGreedySiteStart (f : T → ℝ) (τ : ℝ) (i : J) : J :=
  ⟨(ginibreGreedySiteInterval f τ i).val.val.1.val,
    (ginibreGreedySiteInterval_start_le f τ i).trans_lt i.isLt⟩

theorem ginibreGreedySiteStart_le (f : T → ℝ) (τ : ℝ) (i : J) :
    ginibreGreedySiteStart f τ i ≤ i :=
  ginibreGreedySiteInterval_start_le f τ i

theorem ginibreGreedySiteInterval_eq_of_between (f : T → ℝ) (τ : ℝ) {i j : J}
    (hi : ginibreGreedySiteStart f τ j ≤ i) (hj : i ≤ j) :
    ginibreGreedySiteInterval f τ i=ginibreGreedySiteInterval f τ j := by
  apply ginibreGreedySiteInterval_eq_of_mem
  refine mem_ginibreCutInterval.mpr (Finset.mem_Ico.mpr ⟨hi,?_⟩)
  exact (show i.val≤j.val from hj).trans_lt ((Finset.mem_Ico.mp (mem_ginibreCutInterval.mp
    (ginibreGreedySiteInterval_mem f τ j))).2)

theorem ginibreGreedySiteStart_monotone (f : T → ℝ) (τ : ℝ) :
    Monotone (ginibreGreedySiteStart f τ) := by
  intro i j hij
  by_cases h : ginibreGreedySiteStart f τ j ≤ i
  · exact (show ginibreGreedySiteStart f τ i=ginibreGreedySiteStart f τ j from
      Fin.ext (congrArg (fun z : {a // a∈ginibreGreedyIntervalPartition f τ} ↦ z.val.val.1.val) (ginibreGreedySiteInterval_eq_of_between f τ h hij))).le
  · exact (ginibreGreedySiteStart_le f τ i).trans (le_of_lt (lt_of_not_ge h))

theorem ginibreGreedySiteStart_idem (f : T → ℝ) (τ : ℝ) (i : J) :
    ginibreGreedySiteStart f τ (ginibreGreedySiteStart f τ i)=ginibreGreedySiteStart f τ i :=
  Fin.ext (congrArg (fun z : {a // a∈ginibreGreedyIntervalPartition f τ} ↦ z.val.val.1.val)
    (ginibreGreedySiteInterval_eq_of_between f τ le_rfl (ginibreGreedySiteStart_le f τ i)))

def ginibreDeterministicSiteStart (m : ℕ) (i : J) : J :=
  ⟨i.val/m*m,(Nat.div_mul_le_self _ _).trans_lt i.isLt⟩

theorem ginibreDeterministicSiteStart_le (m : ℕ) (i : J) :
    ginibreDeterministicSiteStart m i ≤ i :=
  Nat.div_mul_le_self _ _

theorem ginibreDeterministicSiteStart_monotone (m : ℕ) :
    Monotone (ginibreDeterministicSiteStart (L:=L) m) :=
  fun _ _ h ↦ Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem ginibreDeterministicSiteStart_idem {m : ℕ} (hm : 0 < m) (i : J) :
    ginibreDeterministicSiteStart m (ginibreDeterministicSiteStart m i)=ginibreDeterministicSiteStart m i := by
  apply Fin.ext
  simp only [ginibreDeterministicSiteStart,Nat.mul_div_cancel _ hm]

def ginibreRefinedGreedySiteStart (f : T → ℝ) (τ : ℝ) (m : ℕ) (i : J) : J :=
  max (ginibreGreedySiteStart f τ i) (ginibreDeterministicSiteStart m i)

theorem ginibreRefinedGreedySiteStart_le (f : T → ℝ) (τ : ℝ) (m : ℕ) (i : J) :
    ginibreRefinedGreedySiteStart f τ m i ≤ i :=
  max_le (ginibreGreedySiteStart_le f τ i) (ginibreDeterministicSiteStart_le m i)

theorem ginibreRefinedGreedySiteStart_monotone (f : T → ℝ) (τ : ℝ) (m : ℕ) :
    Monotone (ginibreRefinedGreedySiteStart f τ m) :=
  fun _ _ h ↦ max_le_max (ginibreGreedySiteStart_monotone f τ h)
    (ginibreDeterministicSiteStart_monotone m h)

theorem ginibreRefinedGreedySiteStart_idem (f : T → ℝ) (τ : ℝ) {m : ℕ} (hm : 0 < m) (i : J) :
    ginibreRefinedGreedySiteStart f τ m (ginibreRefinedGreedySiteStart f τ m i)=
      ginibreRefinedGreedySiteStart f τ m i := by
  let j := ginibreRefinedGreedySiteStart f τ m i
  have h₁ : ginibreGreedySiteStart f τ j=ginibreGreedySiteStart f τ i := by
    apply le_antisymm (ginibreGreedySiteStart_monotone f τ (ginibreRefinedGreedySiteStart_le f τ m i))
    exact (ginibreGreedySiteStart_idem f τ i).ge.trans
      (ginibreGreedySiteStart_monotone f τ (le_max_left _ _))
  have h₂ : ginibreDeterministicSiteStart m j=ginibreDeterministicSiteStart m i := by
    apply le_antisymm (ginibreDeterministicSiteStart_monotone m (ginibreRefinedGreedySiteStart_le f τ m i))
    exact (ginibreDeterministicSiteStart_idem hm i).ge.trans
      (ginibreDeterministicSiteStart_monotone m (le_max_right _ _))
  change max (ginibreGreedySiteStart f τ j) (ginibreDeterministicSiteStart m j)=j
  rw [h₁,h₂]
  rfl

theorem ginibreRefinedGreedySiteStart_width (f : T → ℝ) (τ : ℝ) {m : ℕ} (hm : 0 < m) (i : J) :
    i.val<(ginibreRefinedGreedySiteStart f τ m i).val+m := by
  have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (i.val/m))
  have hd : (ginibreDeterministicSiteStart m i).val≤(ginibreRefinedGreedySiteStart f τ m i).val :=
    le_max_right _ _
  apply h.trans_le
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right hd m

theorem card_ginibreRefinedGreedyActiveStarts_le (f : T → ℝ) (τ : ℝ) {m b : ℕ}
    (hm : 0 < m) (hL : L ≤ b*m) :
    (Finset.univ.filter (ginibreVolterraActiveStart (ginibreRefinedGreedySiteStart f τ m))).card≤
      ginibreGreedyIntervalCount f τ*b := by
  let P := {z // z∈ginibreGreedyIntervalPartition f τ}
  let s := ginibreRefinedGreedySiteStart f τ m
  let tag (i : J) : P×Fin b :=
    (ginibreGreedySiteInterval f τ i,⟨i.val/m,(Nat.div_lt_iff_lt_mul hm).mpr (i.isLt.trans_le hL)⟩)
  have hinj : Set.InjOn tag ↑(Finset.univ.filter (ginibreVolterraActiveStart s)) := by
    intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).2.1
    have hj' := (Finset.mem_filter.mp hj).2.1
    have hg : ginibreGreedySiteStart f τ i=ginibreGreedySiteStart f τ j := by
      apply Fin.ext
      exact congrArg (fun t : P×Fin b ↦ t.1.val.val.1.val) h
    have hd : ginibreDeterministicSiteStart m i=ginibreDeterministicSiteStart m j := by
      apply Fin.ext
      exact congrArg (fun t : P×Fin b ↦ t.2.val*m) h
    rw [← hi',← hj']
    exact congrArg₂ max hg hd
  have H := Finset.card_le_card_of_injOn tag
    (fun _ _ ↦ Finset.mem_univ (α:=P×Fin b) _) hinj
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    ginibreGreedyIntervalCount,s,P] using H

end NHBandPoisson
