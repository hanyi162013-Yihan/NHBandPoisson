module

public import NHBandPoisson.FinitePoissonStateMatching
public import NHBandPoisson.FiniteWindowMeanIntensity

/-! A displacement bound depends only on the two finite counting
measures and is invariant under the choice of enumeration. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.FinitePlanarPoisson

theorem MatchesWithin.trans {p q t : State} {r s : ℝ}
    (h₁ : MatchesWithin r p q) (h₂ : MatchesWithin s q t) : MatchesWithin (r+s) p t := by
  obtain ⟨e,he⟩ := h₁
  obtain ⟨f,hf⟩ := h₂
  refine ⟨e.trans f,fun j ↦ ?_⟩
  let x := p.2 j.val
  let y := q.2 (e j).val
  let z := t.2 (f (e j)).val
  change ‖x-z‖≤r+s
  calc
    _ = ‖(x-y)+(y-z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x-y‖+‖y-z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (he j) (hf (e j))

theorem matchesWithin_zero_of_configuration_eq {p q : State}
    (h : configuration p = configuration q) : MatchesWithin 0 p q := by
  let B (z : ℂ) : Set ℂ := {z}
  apply matchesWithin_of_equal_cell_counts p q (B:=B)
  · exact fun _ _ hne ↦ disjoint_singleton.mpr hne
  · intro j _
    exact ⟨p.2 j,mem_singleton _⟩
  · intro j _
    exact ⟨q.2 j,mem_singleton _⟩
  · intro z
    let xp (j : ↥(Finset.range p.1)) := p.2 j.val
    let xq (j : ↥(Finset.range q.1)) := q.2 j.val
    have hMass : (PlanarVagueMeasure.ofFinite xp).measure (B z) =
        (PlanarVagueMeasure.ofFinite xq).measure (B z) := by
      change (configuration p).measure (B z) = (configuration q).measure (B z)
      rw [h]
    rw [measure_ofFinite_eq_windowCount xp (measurableSet_singleton z),
      measure_ofFinite_eq_windowCount xq (measurableSet_singleton z)] at hMass
    exact_mod_cast hMass
  · intro z x y hx hy
    rw [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy,sub_self,norm_zero]

theorem MatchesWithin.congr_configuration {p q p' q' : State} {r : ℝ}
    (h : MatchesWithin r p q)
    (hp : configuration p' = configuration p) (hq : configuration q = configuration q') :
    MatchesWithin r p' q' := by
  simpa only [zero_add,add_zero] using
    ((matchesWithin_zero_of_configuration_eq hp).trans h).trans (matchesWithin_zero_of_configuration_eq hq)

end NHBandPoisson.FinitePlanarPoisson
