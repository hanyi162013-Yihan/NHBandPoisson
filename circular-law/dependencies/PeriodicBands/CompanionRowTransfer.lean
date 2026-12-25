module

public import PeriodicBands.ScalarRecurrenceTransfer
public import Mathlib.Analysis.Complex.Norm

/-! # The literal shifted one-row companion transfer, in arbitrary dimension -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

def oneRowCompanion {d : ℕ} (a : Fin d → ℂ) (β : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if h : i.val + 1 < d then (1 : Matrix (Fin d) (Fin d) ℂ) ⟨i.val + 1, h⟩ j else -β⁻¹ * a j

theorem one_row_companion_castSucc {n : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (i : Fin n) (j : Fin (n + 1)) :
    oneRowCompanion a β i.castSucc j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ j := by
  simp only [oneRowCompanion, Fin.val_castSucc, show i.val + 1 < n + 1 by omega, dite_true]
  rfl

theorem one_row_companion_last {n : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (j : Fin (n + 1)) :
    oneRowCompanion a β (Fin.last n) j = -β⁻¹ * a j := by
  simp only [oneRowCompanion, Fin.val_last, lt_self_iff_false, dite_false]

theorem scalar_recurrence_eq_companion {w : ℕ} (a : Fin (2 * w + 1) → ℂ) (z : ℂ) :
    scalarRecurrenceTransfer a z = oneRowCompanion
      (fun j : Fin (2 * w) => a ⟨j.val, by omega⟩ - if j.val = w then z else 0) (a ⟨2 * w, by omega⟩) := by
  rfl

theorem one_row_companion_gram {n : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) :
    (oneRowCompanion a β).conjTranspose * oneRowCompanion a β =
      1 - Matrix.vecMulVec (Pi.single 0 (1 : ℂ)) (Pi.single 0 (1 : ℂ)) +
        Matrix.vecMulVec (fun i => star (β⁻¹ * a i)) (fun j => β⁻¹ * a j) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.conjTranspose_apply, one_row_companion_castSucc, one_row_companion_last,
    star_neg, neg_mul_neg, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hEarly : (∑ k : Fin n, star ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k.succ i) *
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k.succ j) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j - (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i * (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) j := by
    have hFull : (∑ k : Fin (n + 1), star ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k i) *
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k j) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j := by
      change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).conjTranspose * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i j = _
      simp
    rw [Fin.sum_univ_succ] at hFull
    have hZero (k : Fin (n + 1)) : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 k = (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) k := by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hZero, hZero] at hFull
    have hStar : star ((Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i) = (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i := by simp [Pi.single_apply]
    rw [hStar] at hFull
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hFull)
  rw [hEarly]
  simp only [neg_mul, star_neg, mul_neg, neg_neg]

end PeriodicBands
