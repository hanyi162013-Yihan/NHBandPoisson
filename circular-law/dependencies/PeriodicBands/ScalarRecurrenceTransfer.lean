module

public import PeriodicBands.ScalarMiddlePanelEquation

/-! # Actual one-row scalar transfers and chronological prefix states -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def scalarRecurrenceTransfer {w : ℕ} (a : Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ :=
  fun i j => if h : i.val + 1 < 2 * w then (1 : Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ) ⟨i.val + 1, h⟩ j
    else -(a ⟨2 * w, by omega⟩)⁻¹ * (a ⟨j.val, by omega⟩ - if j.val = w then z else 0)

def scalarMiddleRowAt {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (n : ℕ) : Fin (2 * w + 1) → ℂ :=
  if h : n < w then a ⟨n, h⟩ else 0

def scalarTransferPrefix {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    ℕ → Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ
  | 0 => 1
  | n + 1 => scalarRecurrenceTransfer (scalarMiddleRowAt a n) z * scalarTransferPrefix a z n

def scalarTransferState {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) (n : ℕ) : Fin (2 * w) → ℂ := scalarTransferPrefix a z n *ᵥ u

theorem scalar_transfer_shift_row {w : ℕ} (a : Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) (i : Fin (2 * w)) (hi : i.val + 1 < 2 * w) :
    (scalarRecurrenceTransfer a z *ᵥ u) i = u ⟨i.val + 1, hi⟩ := by
  change (∑ j, scalarRecurrenceTransfer a z i j * u j) = _
  simp only [scalarRecurrenceTransfer, hi, dite_true]
  change ((1 : Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ) *ᵥ u) ⟨i.val + 1, hi⟩ = _
  rw [Matrix.one_mulVec]

theorem scalar_transfer_last_row {w : ℕ} (hw : 0 < w) (a : Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) :
    (scalarRecurrenceTransfer a z *ᵥ u) ⟨2 * w - 1, by omega⟩ =
      -(a ⟨2 * w, by omega⟩)⁻¹ *
        ((∑ j : Fin (2 * w), a ⟨j.val, by omega⟩ * u j) - z * u ⟨w, by omega⟩) := by
  change (∑ j, scalarRecurrenceTransfer a z ⟨2 * w - 1, by omega⟩ j * u j) = _
  simp only [scalarRecurrenceTransfer, show ¬(2 * w - 1 + 1 < 2 * w) by omega, dite_false]
  simp only [Matrix.mul_assoc, mul_assoc, mul_sub, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have hSum : (∑ j : Fin (2 * w), if j.val = w then z * u j else 0) = z * u ⟨w, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨w, by omega⟩ : Fin (2 * w))]
    · simp
    · intro j hj hne
      have hv : j.val ≠ w := by intro h; apply hne; exact Fin.ext h
      simp [hv]
    · simp
  rw [hSum]

theorem scalar_transfer_endpoint_equation {w : ℕ} (hw : 0 < w)
    (a : Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ)
    (hEndpoint : a ⟨2 * w, by omega⟩ ≠ 0) :
    a ⟨2 * w, by omega⟩ * (scalarRecurrenceTransfer a z *ᵥ u) ⟨2 * w - 1, by omega⟩ +
      (∑ j : Fin (2 * w), a ⟨j.val, by omega⟩ * u j) = z * u ⟨w, by omega⟩ := by
  rw [scalar_transfer_last_row hw]
  field_simp
  <;> ring

theorem scalar_transfer_state_zero {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) : scalarTransferState a z u 0 = u := by
  simp only [scalarTransferState, scalarTransferPrefix, Matrix.one_mulVec]

theorem scalar_transfer_state_succ {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (u : Fin (2 * w) → ℂ) (n : ℕ) :
    scalarTransferState a z u (n + 1) = scalarRecurrenceTransfer (scalarMiddleRowAt a n) z *ᵥ scalarTransferState a z u n := by
  simp only [scalarTransferState, scalarTransferPrefix, Matrix.mulVec_mulVec]

end PeriodicBands
