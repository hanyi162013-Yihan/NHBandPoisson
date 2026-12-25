module

public import NHBandPoisson.FiniteNearestTieTimes

/-! Once the mesh separates distinct tie times and avoids ties at
its nodes, the observed number of changes equals the geometric count. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem exists_separation_of_finite_real_set {S : Set ℝ} (hS : S.Finite) :
    ∃ ε > (0 : ℝ), ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε ≤ dist a b := by
  classical
  let U := hS.toFinset
  let D := ((U ×ˢ U).filter (fun p : ℝ × ℝ ↦ p.1 ≠ p.2)).image (fun p ↦ dist p.1 p.2)
  have hMem {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : dist a b ∈ D :=
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr ha,hS.mem_toFinset.mpr hb⟩,hne⟩,rfl⟩
  by_cases hN : D.Nonempty
  · let ε := D.min' hN
    have hE : ε ∈ D := D.min'_mem hN
    obtain ⟨⟨a,b⟩,hP,hD⟩ := Finset.mem_image.mp hE
    have hε : 0 < ε := hD ▸ dist_pos.mpr (Finset.mem_filter.mp hP).2
    exact ⟨ε,hε,fun _ ha _ hb hne ↦ D.min'_le _ (hMem ha hb hne)⟩
  · exact ⟨1,zero_lt_one,fun _ ha _ hb hne ↦ (hN ⟨_,hMem ha hb hne⟩).elim⟩

theorem exists_gridCell_of_ne_nodes {t : ℕ → ℝ} {m : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (t 0) (t m)) (hNode : ∀ j ≤ m, t j ≠ x) :
    ∃ j < m, t j < x ∧ x < t (j+1) := by
  classical
  have hm : m ≠ 0 := by
    intro he
    subst m
    exact hx.1.not_ge hx.2.le
  have hEx : ∃ j : ℕ, j < m ∧ x < t (j+1) := by
    refine ⟨m-1, by omega, ?_⟩
    simpa only [show m-1+1 = m by omega] using hx.2
  let j := Nat.find hEx
  have hj : j < m ∧ x < t (j+1) := Nat.find_spec hEx
  have hLe : t j ≤ x := by
    by_contra! hGt
    have h₀ : j ≠ 0 := fun hz ↦ hx.1.not_ge (hz ▸ hGt.le)
    have h₁ : j-1 < j := by omega
    have hPr : j-1 < m ∧ x < t ((j-1)+1) :=
      ⟨by omega,by simpa only [show j-1+1 = j by omega] using hGt⟩
    exact (Nat.find_min hEx h₁) hPr
  exact ⟨j,hj.1,lt_of_le_of_ne hLe (hNode j hj.1.le),hj.2⟩

set_option maxHeartbeats 8500000 in
theorem gridNearestChanges_eq_ncard_nearestTieTimes_of_subsingleton_cells
    {I : Type*} [Finite I] [DecidableEq I] (x : I → ℂ) (hx : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ)
    (w : ℕ → I) (hWin : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hCell : ∀ j < m, (nearestTieTimes x ∩ Ioo (t j) (t (j+1))).Subsingleton) :
    (∑ j ∈ Finset.range m, if w j ≠ w (j+1) then 1 else 0 : ℕ) =
      (nearestTieTimes x ∩ Ioo (t 0) (t m)).ncard := by
  classical
  let S := nearestTieTimes x ∩ Ioo (t 0) (t m)
  have hS : S.Finite := (nearestTieTimes_finite_of_injective x hx).inter_of_left _
  let F := hS.toFinset
  let C (j : ℕ) := F.filter (fun a ↦ a ∈ Ioo (t j) (t (j+1)))
  have hFC {j : ℕ} {a : ℝ} : a ∈ C j ↔ a ∈ S ∧ a ∈ Ioo (t j) (t (j+1)) := by
    rw [show C j = F.filter _ from rfl, Finset.mem_filter, hS.mem_toFinset]
  have hCover : (Finset.range m).biUnion C = F := by
    ext a
    rw [Finset.mem_biUnion,hS.mem_toFinset]
    constructor
    · rintro ⟨j,_,hj⟩
      exact (hFC.mp hj).1
    · intro ha
      have hN : ∀ j ≤ m, t j ≠ a := fun j hj he ↦
        not_mem_nearestTieTimes_of_strictNearestAt (hWin j hj) (he.symm ▸ ha.1)
      obtain ⟨j,hj,hA,hB⟩ := exists_gridCell_of_ne_nodes ha.2 hN
      exact ⟨j,Finset.mem_range.mpr hj,hFC.mpr ⟨ha,⟨hA,hB⟩⟩⟩
  have hDis : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hi := (hFC.mp ha).2
    have hj := (hFC.mp hb).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge (hj.1.le.trans' (ht.monotone (by omega : i+1 ≤ j)))
    · exact hj.2.not_ge (hi.1.le.trans' (ht.monotone (by omega : j+1 ≤ i)))
  have hOne (j : ℕ) (hj : j < m) : (C j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := hFC.mp ha
    have hb' := hFC.mp hb
    exact hCell j hj ⟨ha'.1.1,ha'.2⟩ ⟨hb'.1.1,hb'.2⟩
  have hNon (j : ℕ) (hj : j < m) : (C j).Nonempty ↔ w j ≠ w (j+1) := by
    rw [← nearestTieTimes_inter_Ioo_nonempty_iff (ht (Nat.lt_succ_self j)) (hWin j hj.le) (hWin (j+1) hj)]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(hFC.mp ha).1.1,(hFC.mp ha).2⟩
    · rintro ⟨a,ha,haI⟩
      have hS' : a ∈ S := ⟨ha,⟨(ht.monotone (Nat.zero_le j)).trans_lt haI.1,
        haI.2.trans_le (ht.monotone (show j+1 ≤ m from hj))⟩⟩
      exact ⟨a,hFC.mpr ⟨hS',haI⟩⟩
  rw [Set.ncard_eq_toFinset_card S hS]
  change _ = F.card
  rw [← hCover,Finset.card_biUnion hDis]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  by_cases he : w j ≠ w (j+1)
  · rw [ite_eq_left he]
    exact le_antisymm (Finset.card_pos.mpr ((hNon j h).mpr he)) (hOne j h)
  · rw [ite_eq_right he, Finset.not_nonempty_iff_eq_empty.mp (mt (hNon j h).mp he), Finset.card_empty]

theorem gridNearestChanges_eq_ncard_nearestTieTimes
    {I : Type*} [Finite I] [DecidableEq I] (x : I → ℂ) (hx : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ)
    (w : ℕ → I) (hWin : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    {ε : ℝ} (hSmall : ∀ j < m, t (j+1)-t j < ε)
    (hSep : ∀ a ∈ nearestTieTimes x ∩ Ioo (t 0) (t m),
      ∀ b ∈ nearestTieTimes x ∩ Ioo (t 0) (t m), a ≠ b → ε ≤ dist a b) :
    (∑ j ∈ Finset.range m, if w j ≠ w (j+1) then 1 else 0 : ℕ) =
      (nearestTieTimes x ∩ Ioo (t 0) (t m)).ncard := by
  apply gridNearestChanges_eq_ncard_nearestTieTimes_of_subsingleton_cells x hx t ht m w hWin
  intro j hj a ha b hb
  have hSub : nearestTieTimes x ∩ Ioo (t j) (t (j+1)) ⊆ nearestTieTimes x ∩ Ioo (t 0) (t m) :=
    fun z hz ↦ ⟨hz.1,⟨(ht.monotone (Nat.zero_le j)).trans_lt hz.2.1,
      hz.2.2.trans_le (ht.monotone (show j+1 ≤ m from hj))⟩⟩
  by_contra hNe
  have h := hSep a (hSub ha) b (hSub hb) hNe
  rw [Real.dist_eq] at h
  have hDist : |a-b| < t (j+1)-t j := abs_lt.mpr ⟨by linarith [ha.2.1,hb.2.2],by linarith [ha.2.2,hb.2.1]⟩
  exact h.not_gt (hDist.trans (hSmall j hj))

end NHBandPoisson
