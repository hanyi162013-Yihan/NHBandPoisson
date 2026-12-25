module

public import PeriodicBands.ScalarWordTrajectory

/-! # The actual finite row equations on all initial and generated coordinates -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

def scalarFiniteWindowCoefficient {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ)
    (t : Fin n) (p : ℕ) : ℂ :=
  if h : t.val ≤ p ∧ p ≤ t.val + 2 * w then a t ⟨p - t.val, by omega⟩ else 0

def scalarFiniteRecurrenceMatrix {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin (2 * w + n)) ℂ :=
  fun t p => scalarFiniteWindowCoefficient a t p.val - if p.val = t.val + w then z else 0

theorem scalar_finite_window_sum {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (t : Fin n) (f : ℕ → ℂ) :
    (∑ k : Fin (2 * w + 1), a t k * f (t.val + k.val)) =
      ∑ p : Fin (2 * w + n), scalarFiniteWindowCoefficient a t p.val * f p.val := by
  let g := fun p => scalarFiniteWindowCoefficient a t p * f p
  have hAt (k : Fin (2 * w + 1)) : g (t.val + k.val) = a t k * f (t.val + k.val) := by
    simp [g, scalarFiniteWindowCoefficient,
      show t.val ≤ t.val + k.val ∧ t.val + k.val ≤ t.val + 2 * w by omega]
  calc
    _ = ∑ k : Fin (2 * w + 1), g (t.val + k.val) := Finset.sum_congr rfl (fun k _ => (hAt k).symm)
    _ = ∑ k ∈ Finset.range (2 * w + 1), g (t.val + k) := Fin.sum_univ_eq_sum_range (fun k => g (t.val + k)) (2 * w + 1)
    _ = ∑ p ∈ Finset.range (2 * w + n), if t.val ≤ p ∧ p ≤ t.val + 2 * w then g p else 0 :=
      sum_range_shifted_window (by omega) g
    _ = ∑ p ∈ Finset.range (2 * w + n), g p := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : t.val ≤ p ∧ p ≤ t.val + 2 * w <;> simp [h, g, scalarFiniteWindowCoefficient]
    _ = _ := (Fin.sum_univ_eq_sum_range g (2 * w + n)).symm

theorem scalar_finite_center_sum {w n : ℕ} (t : Fin n) (z : ℂ) (f : ℕ → ℂ) :
    (∑ p : Fin (2 * w + n), (if p.val = t.val + w then z else 0) * f p.val) = z * f (t.val + w) := by
  rw [Finset.sum_eq_single (⟨t.val + w, by omega⟩ : Fin (2 * w + n))]
  · simp
  · intro p _ hp
    have hNe : p.val ≠ t.val + w := by intro h; apply hp; exact Fin.ext h
    simp only [hNe, ite_false, zero_mul]
  · simp

theorem scalar_finite_recurrence_matrix_action {w n : ℕ}
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (f : ℕ → ℂ) (t : Fin n) :
    (scalarFiniteRecurrenceMatrix a z *ᵥ (fun p => f p.val)) t =
      (∑ k : Fin (2 * w + 1), a t k * f (t.val + k.val)) - z * f (t.val + w) := by
  simp only [Matrix.mulVec, dotProduct, scalarFiniteRecurrenceMatrix, sub_mul, Finset.sum_sub_distrib]
  rw [← scalar_finite_window_sum, scalar_finite_center_sum]

theorem scalar_finite_trajectory_annihilated {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (u : Fin (2 * w) → ℂ)
    (hEndpoint : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0) :
    scalarFiniteRecurrenceMatrix a z *ᵥ (fun p => scalarWordTrajectory hw (scalarFiniteRowAt a) z u p.val) = 0 := by
  ext t
  rw [scalar_finite_recurrence_matrix_action]
  have h := scalar_word_trajectory_recurrence hw (scalarFiniteRowAt a) z u t.val
    (by rw [scalar_finite_row_at_inside]; exact hEndpoint t)
  rw [scalar_finite_row_at_inside] at h
  rw [h, sub_self]
  rfl

end PeriodicBands
