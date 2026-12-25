module

public import NHBandPoisson.CrossoverVolterraDefectScaling
public import Mathlib.Data.Finset.Lattice.Fold

/-! Add a cut immediately after each failed transfer. Refining a reset
partition this way costs at most one new active start per failure. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L

def crossoverVolterraLatestDefectCut (D : Finset J) (i : J) : J :=
  (D.filter (fun q => q ≤ i)).sup id

theorem crossoverVolterraLatestDefectCut_le (D : Finset J) (i : J) :
    crossoverVolterraLatestDefectCut D i ≤ i :=
  Finset.sup_le (fun _ h => (Finset.mem_filter.mp h).2)

theorem le_crossoverVolterraLatestDefectCut_of_mem {D : Finset J} {i q : J}
    (hq : q ∈ D) (hqi : q ≤ i) : q ≤ crossoverVolterraLatestDefectCut D i :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hq,hqi⟩)

theorem crossoverVolterraLatestDefectCut_monotone (D : Finset J) :
    Monotone (crossoverVolterraLatestDefectCut D) := by
  intro i j h
  apply Finset.sup_mono
  intro a ha
  obtain ⟨hD,hi⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hD,hi.trans h⟩

theorem crossoverVolterraLatestDefectCut_idem (D : Finset J) (i : J) :
    crossoverVolterraLatestDefectCut D (crossoverVolterraLatestDefectCut D i) =
      crossoverVolterraLatestDefectCut D i := by
  unfold crossoverVolterraLatestDefectCut
  congr 1
  ext q
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.trans (crossoverVolterraLatestDefectCut_le D i)⟩,
    fun h => ⟨h.1,le_crossoverVolterraLatestDefectCut_of_mem h.1 h.2⟩⟩

theorem mem_of_crossoverVolterraLatestDefectCut_eq {D : Finset J} {i : J}
    (hi : 0 < i.val) (he : crossoverVolterraLatestDefectCut D i = i) : i ∈ D := by
  let T := D.filter (fun q => q ≤ i)
  have hT : T.Nonempty := by
    by_contra h
    have h₀ : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change T.sup id = i at he
    rw [h₀,Finset.sup_empty] at he
    exact (Nat.ne_of_gt hi) ((congrArg Fin.val he.symm).trans rfl)
  have hm : T.sup id ∈ id '' (T : Set J) := Finset.sup_mem_of_nonempty hT
  change T.sup id = i at he
  rw [he,Set.image_id] at hm
  exact (Finset.mem_filter.mp hm).1

def crossoverVolterraDefectRefinedStart (D : Finset J) (s : J → J) (i : J) : J :=
  max (s i) (crossoverVolterraLatestDefectCut D i)

theorem crossoverVolterraDefectRefinedStart_le (D : Finset J) (s : J → J)
    (h : ∀ i, s i ≤ i) (i : J) : crossoverVolterraDefectRefinedStart D s i ≤ i :=
  max_le (h i) (crossoverVolterraLatestDefectCut_le D i)

theorem crossoverVolterraDefectRefinedStart_monotone (D : Finset J) (s : J → J)
    (h : Monotone s) : Monotone (crossoverVolterraDefectRefinedStart D s) :=
  fun _ _ hij => max_le_max (h hij) (crossoverVolterraLatestDefectCut_monotone D hij)

theorem crossoverVolterraDefectRefinedStart_idem (D : Finset J) (s : J → J)
    (h : ∀ i, s i ≤ i) (hIdem : ∀ i, s (s i) = s i) (i : J) :
    crossoverVolterraDefectRefinedStart D s (crossoverVolterraDefectRefinedStart D s i) =
      crossoverVolterraDefectRefinedStart D s i := by
  apply le_antisymm (crossoverVolterraDefectRefinedStart_le D s h _)
  rcases le_total (s i) (crossoverVolterraLatestDefectCut D i) with hi | hi
  · unfold crossoverVolterraDefectRefinedStart
    rw [max_eq_right hi]
    exact (crossoverVolterraLatestDefectCut_idem D i).ge.trans (le_max_right _ _)
  · unfold crossoverVolterraDefectRefinedStart
    rw [max_eq_left hi]
    exact (hIdem i).ge.trans (le_max_left _ _)

theorem card_crossoverVolterraDefectRefinedStart_le (D : Finset J) (s : J → J) :
    (Finset.univ.filter (ginibreVolterraActiveStart (crossoverVolterraDefectRefinedStart D s))).card ≤
      (Finset.univ.filter (ginibreVolterraActiveStart s)).card + D.card := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter (ginibreVolterraActiveStart s)) ∪ D) ?_).trans
    (Finset.card_union_le _ _)
  intro q hq
  have h := (Finset.mem_filter.mp hq).2
  have he : max (s q) (crossoverVolterraLatestDefectCut D q) = q := h.1
  rcases le_total (s q) (crossoverVolterraLatestDefectCut D q) with h₁ | h₁
  · exact Finset.mem_union_right _ (mem_of_crossoverVolterraLatestDefectCut_eq h.2
      ((max_eq_right h₁).symm.trans he))
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(max_eq_left h₁).symm.trans he,h.2⟩)

theorem notMem_of_crossoverVolterraDefectRefinedStart_le {D : Finset J} {s : J → J}
    {a b q : J} (hStart : crossoverVolterraDefectRefinedStart D s b ≤ a)
    (ha : a < q) (hb : q ≤ b) : q ∉ D := by
  intro hq
  exact (not_le_of_gt ha) ((le_crossoverVolterraLatestDefectCut_of_mem hq hb).trans
    ((le_max_right _ _).trans hStart))

end NHBandPoisson
