module

public import NHBandPoisson.GinibreFinDyadicIntervals
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite disjoint interval families on a cut ring. Taking a
nonempty prefix in each member preserves the family size and disjointness. -/

@[expose] public noncomputable section

namespace NHBandPoisson

abbrev GinibreLineInterval (L : ℕ) :=
  {p : Fin (L+1) × Fin (L+1) // p.1<p.2}

instance (L : ℕ) : Fintype (GinibreLineInterval L) :=
  Fintype.ofFinite _

variable {L : ℕ}
local notation "J" => GinibreLineInterval L

def ginibreLineIntervalSites (i : J) : Finset (Fin L) :=
  ginibreCutInterval L i.val.1.val i.val.2.val

theorem ginibreLineIntervalSites_nonempty (i : J) :
    (ginibreLineIntervalSites i).Nonempty := by
  have hi : i.val.1.val<i.val.2.val := i.property
  have hl : i.val.1.val<L := hi.trans_le (Nat.le_of_lt_succ i.val.2.isLt)
  refine ⟨⟨i.val.1.val,hl⟩,?_⟩
  exact mem_ginibreCutInterval.mpr (Finset.mem_Ico.mpr ⟨le_rfl,i.property⟩)

theorem ginibreLineIntervalSites_mem_cutIntervals (i : J) :
    ginibreLineIntervalSites i∈ginibreCutIntervals L :=
  ⟨i.val.1.val,i.val.2.val,Nat.le_of_lt_succ i.val.2.isLt,rfl⟩

def ginibreDisjointLineIntervalFamilies (L j : ℕ) : Finset (Finset (GinibreLineInterval L)) := by
  classical
  exact Finset.univ.filter fun s ↦ s.card≤j ∧
    (s:Set (GinibreLineInterval L)).PairwiseDisjoint (@ginibreLineIntervalSites L)

theorem mem_ginibreDisjointLineIntervalFamilies {j : ℕ} {ss : Finset J} :
    ss∈ginibreDisjointLineIntervalFamilies L j ↔
      ss.card≤j ∧ (ss:Set J).PairwiseDisjoint ginibreLineIntervalSites := by
  classical
  simp [ginibreDisjointLineIntervalFamilies]

theorem ginibreDisjointLineIntervalFamilies_nonempty (L j : ℕ) :
    (ginibreDisjointLineIntervalFamilies L j).Nonempty := by
  refine ⟨∅,mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp,?_⟩⟩
  simp

theorem ginibreDisjointLineIntervalFamilies_sites {j : ℕ} {ss : Finset J}
    (hss : ss∈ginibreDisjointLineIntervalFamilies L j) :
    let es := ss.image ginibreLineIntervalSites
    Set.InjOn ginibreLineIntervalSites (ss:Set J) ∧ es.card≤j ∧
      (∀ s∈es, s∈ginibreCutIntervals L) ∧ (es:Set (Finset (Fin L))).PairwiseDisjoint id := by
  intro es
  obtain ⟨hCard,hDisj⟩ := mem_ginibreDisjointLineIntervalFamilies.mp hss
  refine ⟨?_,Finset.card_image_le.trans hCard,?_,?_⟩
  · intro a ha b hb he
    by_contra hne
    obtain ⟨z,hz⟩ := ginibreLineIntervalSites_nonempty a
    exact Finset.disjoint_left.mp (hDisj ha hb hne) hz (he ▸ hz)
  · intro s hs
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
    exact ginibreLineIntervalSites_mem_cutIntervals a
  · intro a ha b hb hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact hDisj hu hv (fun he ↦ hne (congrArg ginibreLineIntervalSites he))

def ginibreDisjointIntervalSumMaximum (j : ℕ) (f : J → ℝ) : ℝ :=
  (ginibreDisjointLineIntervalFamilies L j).sup'
    (ginibreDisjointLineIntervalFamilies_nonempty L j) (fun ss ↦ ∑ i∈ss, f i)

theorem sum_le_ginibreDisjointIntervalSumMaximum {j : ℕ} (f : J → ℝ) (ss : Finset J)
    (hs : ss∈ginibreDisjointLineIntervalFamilies L j) :
    (∑ i∈ss, f i)≤ginibreDisjointIntervalSumMaximum j f :=
  Finset.le_sup' (f:=fun ss ↦ ∑ i∈ss, f i) hs

def ginibreLineIntervalPrefixes (i : J) : Finset J :=
  Finset.univ.filter fun s ↦ s.val.1=i.val.1 ∧ s.val.2≤i.val.2

theorem ginibreLineIntervalPrefixes_nonempty (i : J) : (ginibreLineIntervalPrefixes i).Nonempty :=
  ⟨i,by simp [ginibreLineIntervalPrefixes]⟩

theorem ginibreLineIntervalSites_subset_of_mem_prefixes {i s : J}
    (hs : s∈ginibreLineIntervalPrefixes i) :
    ginibreLineIntervalSites s⊆ginibreLineIntervalSites i := by
  have hs' := (Finset.mem_filter.mp hs).2
  intro x hx
  have h := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hx)
  apply mem_ginibreCutInterval.mpr
  exact Finset.mem_Ico.mpr ⟨by rw [← hs'.1]; exact h.1,h.2.trans_le hs'.2⟩

def ginibreLineIntervalPrefixMaximum (f : J → ℝ) (i : J) : ℝ :=
  (ginibreLineIntervalPrefixes i).sup' (ginibreLineIntervalPrefixes_nonempty i) f

theorem sum_ginibreLineIntervalPrefixMaximum_le {j : ℕ} (f : J → ℝ)
    (ss : Finset J) (hs : ss∈ginibreDisjointLineIntervalFamilies L j) :
    (∑ i∈ss, ginibreLineIntervalPrefixMaximum f i)≤ginibreDisjointIntervalSumMaximum j f := by
  classical
  have h (i : J) : ∃ a∈ginibreLineIntervalPrefixes i, ginibreLineIntervalPrefixMaximum f i=f a :=
    Finset.exists_mem_eq_sup' (ginibreLineIntervalPrefixes_nonempty i) f
  choose m hm he using h
  obtain ⟨hCard,hDisj⟩ := mem_ginibreDisjointLineIntervalFamilies.mp hs
  have hSub (a : J) : ginibreLineIntervalSites (m a)⊆ginibreLineIntervalSites a :=
    ginibreLineIntervalSites_subset_of_mem_prefixes (hm a)
  have hInj : Set.InjOn m (ss:Set J) := by
    intro a ha b hb h
    by_contra hn
    obtain ⟨i,hi⟩ := ginibreLineIntervalSites_nonempty (m a)
    exact Finset.disjoint_left.mp (hDisj ha hb hn) (hSub a hi) (hSub b (h ▸ hi))
  have hD : (ss.image m : Set J).PairwiseDisjoint ginibreLineIntervalSites := by
    intro a ha b hb hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact (hDisj hi hj (fun he ↦ hne (congrArg m he))).mono (hSub i) (hSub j)
  have hm' : ss.image m∈ginibreDisjointLineIntervalFamilies L j :=
    mem_ginibreDisjointLineIntervalFamilies.mpr ⟨Finset.card_image_le.trans hCard,hD⟩
  have hS := sum_le_ginibreDisjointIntervalSumMaximum f (ss.image m) hm'
  rw [Finset.sum_image hInj] at hS
  simpa only [he] using hS

end NHBandPoisson
