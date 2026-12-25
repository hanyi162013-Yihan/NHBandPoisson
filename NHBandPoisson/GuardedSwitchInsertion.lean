module

public import NHBandPoisson.NearestTieInsertion

/-! When an inserted middle point wins between two guards, it replaces
their one mutual switch by two switches. The guards shield every time
outside the interval. -/

@[expose] public section

open Metric Set

namespace NHBandPoisson

private theorem window_eq_union_of_inter_Icc {S E : Set ℝ} {a b p q : ℝ}
    (hE : S ∩ Icc a b = E) (hp : p < a) (hq : b < q) :
    S ∩ Ioo p q = (S ∩ (Ioo p q \ Icc a b)) ∪ E := by
  ext t
  rw [← hE]
  constructor
  · rintro ⟨hS,hPQ⟩
    by_cases h : t ∈ Icc a b
    · exact Or.inr ⟨hS,h⟩
    · exact Or.inl ⟨hS,hPQ,h⟩
  · rintro (⟨hS,hPQ,_⟩ | ⟨hS,ht⟩)
    · exact ⟨hS,hPQ⟩
    · exact ⟨hS,hp.trans_le ht.1,ht.2.trans_lt hq⟩

theorem ncard_nearestTieTimes_insert_eq_add_one_of_guards {I : Type*} (x : I → ℂ)
    {l r : I} {u : ℂ} {a m b p q : ℝ} (ha : a < m) (hb : m < b)
    (hp : p < a) (hq : b < q)
    (hLeft : dist (x l) (a : ℂ) < dist u (a : ℂ) ∧ dist u (a : ℂ) < dist (x r) (a : ℂ))
    (hMid : dist u (m : ℂ) < dist (x l) (m : ℂ) ∧ dist u (m : ℂ) < dist (x r) (m : ℂ))
    (hRight : dist (x r) (b : ℂ) < dist u (b : ℂ) ∧ dist u (b : ℂ) < dist (x l) (b : ℂ))
    (hFar : ∀ t ∈ Icc a b, ∀ k, k ≠ l → k ≠ r → dist (x l) (t : ℂ) < dist (x k) (t : ℂ))
    (hFin : (nearestTieTimes x ∩ Ioo p q).Finite) :
    (nearestTieTimes (fun k : Option I ↦ k.elim u x) ∩ Ioo p q).ncard =
      (nearestTieTimes x ∩ Ioo p q).ncard + 1 := by
  let y := fun k : Option I ↦ k.elim u x
  let α := realBisectorTime (x l,x r)
  let β := realBisectorTime (x l,u)
  let γ := realBisectorTime (u,x r)
  have hAB : a < b := ha.trans hb
  obtain ⟨hOld,hα⟩ := nearestTieTimes_inter_Icc_eq_singleton_of_two_competitors
    hAB (hLeft.1.trans hLeft.2) (hRight.1.trans hRight.2)
    (fun t ht k hl hr ↦ Or.inl (hFar t ht k hl hr))
  have hLeftNew : nearestTieTimes y ∩ Icc a m = {β} ∧ β ∈ Ioo a m := by
    apply nearestTieTimes_inter_Icc_eq_singleton_of_two_competitors
      (x:=y) (i:=some l) (j:=none) ha hLeft.1 hMid.1
    intro t ht k hk hn
    cases k with
    | none => exact (hn rfl).elim
    | some k =>
      by_cases hr : k = r
      · subst k
        exact Or.inr (dist_lt_at_real_of_lt_endpoints hLeft.2 hMid.2 ht)
      · exact Or.inl (hFar t ⟨ht.1,ht.2.trans hb.le⟩ k (fun h ↦ hk (congrArg some h)) hr)
  have hRightNew : nearestTieTimes y ∩ Icc m b = {γ} ∧ γ ∈ Ioo m b := by
    apply nearestTieTimes_inter_Icc_eq_singleton_of_two_competitors
      (x:=y) (i:=none) (j:=some r) hb hMid.2 hRight.1
    intro t ht k hn hk
    have hUL := dist_lt_at_real_of_lt_endpoints hMid.1 hRight.2 ht
    cases k with
    | none => exact (hn rfl).elim
    | some k =>
      by_cases hl : k = l
      · subst k
        exact Or.inl hUL
      · exact Or.inl (hUL.trans (hFar t ⟨ha.le.trans ht.1,ht.2⟩ k hl (fun h ↦ hk (congrArg some h))))
  have hNew : nearestTieTimes y ∩ Icc a b = {β,γ} := by
    rw [← Icc_union_Icc_eq_Icc ha.le hb.le,inter_union_distrib_left,hLeftNew.1,hRightNew.1]
    rfl
  have hOff : nearestTieTimes y ∩ (Ioo p q \ Icc a b) =
      nearestTieTimes x ∩ (Ioo p q \ Icc a b) := by
    ext t
    simp only [mem_inter_iff,mem_sdiff, and_congr_left_iff]
    intro ht
    apply mem_nearestTieTimes_option_elim_iff_of_dominated
    by_cases h : t ≤ a
    · exact ⟨l,dist_lt_at_real_of_lt_of_re_le (re_lt_of_strict_distance_exchange ha hLeft.1 hMid.1).le hLeft.1 h⟩
    · have hBt : b ≤ t := by
        by_contra! h'
        exact ht.2 ⟨(lt_of_not_ge h).le,h'.le⟩
      exact ⟨r,dist_lt_at_real_of_lt_of_le_re (re_lt_of_strict_distance_exchange hb hMid.2 hRight.1).le hRight.1 hBt⟩
  let R := nearestTieTimes x ∩ (Ioo p q \ Icc a b)
  have hR : R.Finite := hFin.subset (fun _ ht ↦ ⟨ht.1,ht.2.1⟩)
  have hDis (E : Set ℝ) (hE : E ⊆ Icc a b) : Disjoint R E :=
    Set.disjoint_left.mpr (fun _ ht he ↦ ht.2.2 (hE he))
  have hα' : ({α} : Set ℝ) ⊆ Icc a b := singleton_subset_iff.mpr (Ioo_subset_Icc_self hα)
  have hβγ : ({β,γ} : Set ℝ) ⊆ Icc a b := by
    rintro _ (rfl | rfl)
    · exact ⟨hLeftNew.2.1.le,hLeftNew.2.2.le.trans hb.le⟩
    · exact ⟨ha.le.trans hRightNew.2.1.le,hRightNew.2.2.le⟩
  change (nearestTieTimes y ∩ Ioo p q).ncard = _
  rw [window_eq_union_of_inter_Icc hNew hp hq, hOff,
    window_eq_union_of_inter_Icc hOld hp hq]
  change (R ∪ {β,γ}).ncard = (R ∪ {α}).ncard + 1
  rw [ncard_union_eq (hDis _ hβγ) hR ((finite_singleton γ).insert β),
    ncard_union_eq (hDis _ hα') hR (finite_singleton α),
    ncard_pair (hLeftNew.2.2.trans hRightNew.2.1).ne, ncard_singleton]

end NHBandPoisson
