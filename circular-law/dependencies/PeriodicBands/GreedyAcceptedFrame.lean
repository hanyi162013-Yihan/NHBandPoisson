module

public import PeriodicBands.AcceptedRowFrameExtend
public import PeriodicBands.GreedyProjectionDeficit

/-! # Every finite concrete greedy history has an accepted-row certificate -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def revealedRows {Ω : Type*} {k : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin k))
    (n : ℕ) (x : Fin n → Ω) : Fin n → EuclideanSpace ℂ (Fin k) := fun i => row i.val (x i)

theorem revealedRows_succ {Ω : Type*} {k : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin k))
    (n : ℕ) (x : Fin (n + 1) → Ω) :
    revealedRows row (n + 1) x = Fin.snoc (revealedRows row n (finitePrefix x)) (row n (x (Fin.last n))) := by
  funext i
  cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, revealedRows,
    finitePrefix, Fin.val_last, Fin.val_castSucc]

theorem greedyProjectionHistory_has_accepted_frame {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    Nonempty (AcceptedRowFrame τ (revealedRows row n x) (greedyProjectionHistory τ row n x)
      (greedyAcceptedCount (greedyRowRejected τ row) n x)) := by
  induction n with
  | zero => exact ⟨AcceptedRowFrame.empty τ _⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih (finitePrefix x)
    rw [greedyProjectionHistory, greedyAcceptedCount]
    simp only [greedyRowRejected, decide_eq_true_eq, greedyProjectionTrial]
    split_ifs with h
    · exact ⟨f.reindexRows (revealedRows row (n + 1) x) Fin.castSucc
        (Fin.castSucc_injective n) (fun _ => rfl)⟩
    · rw [revealedRows_succ]
      exact ⟨f.extend hτ (greedyProjectionHistory_is_projection hτ row n (finitePrefix x)) _ (le_of_not_gt h)⟩

theorem greedyProjectionHistory_full_accepted_frame {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω)
    (hFull : greedyProjectionHistory τ row n x = 1) :
    Nonempty (AcceptedRowFrame τ (revealedRows row n x) (greedyProjectionHistory τ row n x) k) := by
  have hZero := (greedyProjectionHistory_full_iff_deficit_zero hτ row n x).mp hFull
  have hCount : greedyAcceptedCount (greedyRowRejected τ row) n x = k := by
    rw [greedyDeficitState_eq_sub_accepted] at hZero
    exact le_antisymm (greedyAcceptedCount_le_dimension hτ row n x) (Nat.sub_eq_zero_iff_le.mp hZero)
  have h := greedyProjectionHistory_has_accepted_frame hτ row n x
  rwa [hCount] at h

end PeriodicBands
