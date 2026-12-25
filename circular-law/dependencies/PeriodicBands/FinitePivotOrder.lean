module

public import PeriodicBands.CappedWeightedMinor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Embedding.Basic

/-! # Extend actual pivot coordinates to a full coordinate ordering and add one complement coordinate -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem finite_pivot_order_exists {N r : ℕ} (c : Fin r → Fin N) (hc : Function.Injective c) :
    ∃ e : (Fin r ⊕ Fin (N - r)) ≃ Fin N, ∀ i, e (Sum.inl i) = c i := by
  classical
  let f := Equiv.ofInjective c hc
  have hRange : Fintype.card (Set.range c) = r := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr f).symm
  have hCompl : Fintype.card ((Set.range c)ᶜ : Set (Fin N)) = N - r := by
    rw [Fintype.card_compl_set, hRange, Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq hCompl).symm
  let e := (f.sumCongr g).trans (Equiv.Set.sumCompl (Set.range c))
  exact ⟨e, fun i => rfl⟩

def selectSingleInSum {r s : ℕ} (i : Fin s) : (Fin r ⊕ Fin 1) ↪ (Fin r ⊕ Fin s) :=
  (Function.Embedding.refl (Fin r)).sumMap ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def appendPivotCoordinate {N r s : ℕ} (e : (Fin r ⊕ Fin s) ≃ Fin N) (i : Fin s) :
    Fin (r + 1) ↪ Fin N :=
  ((finSumFinEquiv (m := r) (n := 1)).symm.toEmbedding.trans (selectSingleInSum i)).trans e.toEmbedding

theorem append_pivot_coordinate_inl {N r s : ℕ} (e : (Fin r ⊕ Fin s) ≃ Fin N)
    (i : Fin s) (j : Fin r) :
    appendPivotCoordinate e i (finSumFinEquiv (Sum.inl j)) = e (Sum.inl j) := by
  simp [appendPivotCoordinate, selectSingleInSum]

theorem append_pivot_coordinate_inr {N r s : ℕ} (e : (Fin r ⊕ Fin s) ≃ Fin N)
    (i : Fin s) (j : Fin 1) :
    appendPivotCoordinate e i (finSumFinEquiv (Sum.inr j)) = e (Sum.inr i) := by
  simp [appendPivotCoordinate, selectSingleInSum]

end PeriodicBands
