module

public import NHBandPoisson.FiniteWindowConfigurationState
public import NHBandPoisson.FinitePoissonStateMatching

/-! A matching of enumerated window states can be read directly as a
matching of the original finite spectral labels. -/

@[expose] public section

noncomputable section

open Function Set

namespace NHBandPoisson.FinitePlanarPoisson

variable {J : Type*} [Fintype J]

def windowStateLabelEquiv (B : Set ℂ) (x : J → ℂ) :
    {i : J // x i ∈ B} ≃ (Finset.range (windowState B x).1 : Set ℕ) := by
  classical
  let s := selectedIndices B x
  let E : {i : J // x i ∈ B} ≃ s :=
    Equiv.subtypeEquivRight fun i ↦ by simp [s, selectedIndices]
  let G : Fin (Fintype.card s) ≃ (Finset.range (windowState B x).1 : Set ℕ) :=
    ⟨fun n ↦ ⟨n.val, Finset.mem_range.mpr n.isLt⟩,
      fun n ↦ ⟨n.val, Finset.mem_range.mp n.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact E.trans ((Fintype.equivFin s).trans G)

theorem windowState_read_windowStateLabelEquiv (B : Set ℂ) (x : J → ℂ) (i : {i : J // x i ∈ B}) :
    (windowState B x).2 ((windowStateLabelEquiv B x) i).val = x i.val := by
  classical
  let s := selectedIndices B x
  let i' : s := ⟨i.val, by simpa [s, selectedIndices] using i.property⟩
  let n := Fintype.equivFin s i'
  change (enumeratedState s x).2 n.val = x i.val
  have hn := n.isLt
  change (if h : n.val < Fintype.card s then
    x (((Fintype.equivFin s).symm ⟨n.val, h⟩).val) else 0) = x i.val
  rw [dite_eq_left hn]
  change x (((Fintype.equivFin s).symm ((Fintype.equivFin s) i')).val) = x i.val
  rw [Equiv.symm_apply_apply]

theorem exists_pointLabelMatching_of_matchesWithin_windowState
    {B : Set ℂ} {x : J → ℂ} {p : State} {r : ℝ}
    (h : MatchesWithin r (windowState B x) p) :
    ∃ e : {i : J // x i ∈ B} ≃ (Finset.range p.1 : Set ℕ),
      ∀ j, ‖x j.val - p.2 (e j).val‖ ≤ r := by
  obtain ⟨e, he⟩ := h
  refine ⟨(windowStateLabelEquiv B x).trans e, fun j ↦ ?_⟩
  simpa only [Equiv.trans_apply, windowState_read_windowStateLabelEquiv] using he (windowStateLabelEquiv B x j)

end NHBandPoisson.FinitePlanarPoisson
