module

public import PeriodicBands.ScalarTransferTrajectory

/-! # Arbitrary chronological scalar words and their exact causal splitting -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def scalarWordPrefix {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    ℕ → Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ
  | 0 => 1
  | n + 1 => scalarRecurrenceTransfer (a n) z * scalarWordPrefix a z n

def scalarWordState {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) (n : ℕ) : Fin (2 * w) → ℂ := scalarWordPrefix a z n *ᵥ u

def scalarFiniteRowAt {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (t : ℕ) : Fin (2 * w + 1) → ℂ :=
  if h : t < n then a ⟨t, h⟩ else 0

theorem scalar_word_state_zero {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ) :
    scalarWordState a z u 0 = u := by
  simp only [scalarWordState, scalarWordPrefix, Matrix.one_mulVec]

theorem scalar_word_state_succ {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) (n : ℕ) :
    scalarWordState a z u (n + 1) = scalarRecurrenceTransfer (a n) z *ᵥ scalarWordState a z u n := by
  simp only [scalarWordState, scalarWordPrefix, Matrix.mulVec_mulVec]

theorem scalar_word_prefix_middle {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (n : ℕ) :
    scalarWordPrefix (scalarMiddleRowAt a) z n = scalarTransferPrefix a z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scalarWordPrefix, scalarTransferPrefix, ih]

theorem scalar_word_prefix_congr {w : ℕ} (a b : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (n : ℕ)
    (h : ∀ t < n, a t = b t) : scalarWordPrefix a z n = scalarWordPrefix b z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPast : ∀ t < n, a t = b t := fun t ht => h t (by omega)
    simp only [scalarWordPrefix, h n (by omega), ih hPast]

theorem scalar_word_prefix_cocycle {w : ℕ} (a : ℕ → Fin (2 * w + 1) → ℂ) (z : ℂ) (n m : ℕ) :
    scalarWordPrefix a z (n + m) = scalarWordPrefix (fun t => a (n + t)) z m * scalarWordPrefix a z n := by
  induction m with
  | zero => simp only [Nat.add_zero, scalarWordPrefix, Matrix.one_mul]
  | succ m ih =>
    change scalarRecurrenceTransfer (a (n + m)) z * scalarWordPrefix a z (n + m) =
      (scalarRecurrenceTransfer (a (n + m)) z * scalarWordPrefix (fun t => a (n + t)) z m) * scalarWordPrefix a z n
    rw [ih, Matrix.mul_assoc]

theorem scalar_finite_row_at_inside {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (i : Fin n) :
    scalarFiniteRowAt a i.val = a i := by
  simp only [scalarFiniteRowAt, i.isLt, dite_true]

end PeriodicBands
