module

public import PeriodicBands.ChronologicalUnitHistory
public import PeriodicBands.FiniteHistoryRestriction

/-! # Each stored residual norm is the test on the corresponding actual prefix -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finiteHistoryPrefix_self {Ω : Type*} {n : ℕ} (h : n ≤ n) (x : Fin n → Ω) :
    finiteHistoryPrefix h x = x := by funext i; rfl

theorem finiteHistoryPrefix_finitePrefix {Ω : Type*} {n N : ℕ} (h : n ≤ N) (x : Fin (N + 1) → Ω) :
    finiteHistoryPrefix h (finitePrefix x) = finiteHistoryPrefix (h.trans (Nat.le_succ N)) x := by
  funext i
  rfl

theorem chronologicalResidualNorms_entry {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) (i : Fin n) :
    chronologicalResidualNorms row n x i =
      ‖chronologicalRowResidual row i.val (finiteHistoryPrefix (Nat.succ_le_of_lt i.isLt) x)‖ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | cast i =>
      simp only [chronologicalResidualNorms, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [ih, finiteHistoryPrefix_finitePrefix]
    | last =>
      simp only [chronologicalResidualNorms, Fin.snoc_last, Fin.val_last, finiteHistoryPrefix_self]
      rfl

end PeriodicBands
