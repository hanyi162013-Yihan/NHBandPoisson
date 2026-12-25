module

public import PeriodicBands.ScalarRecurrenceVariance
public import PeriodicBands.ScalarRecurrenceVarianceRowSum

/-! # The literal ordered completion variance: left Gaussian boundary, original recurrence rows, right Gaussian boundary -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def orderedCompletionVariance {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) : Matrix (Fin (n + 2 * w)) (Fin (n + 2 * w)) ℝ := fun i j =>
  if hLeft : i.val < m then
    if j.val < 2 * w then (2 * w : ℝ)⁻¹ else 0
  else if hMid : i.val < m + n then
    scalarRecurrenceNoiseVariance θ (⟨i.val - m, by omega⟩ : Fin n) j
  else if n ≤ j.val then (2 * w : ℝ)⁻¹ else 0

theorem ordered_completion_variance_nonneg {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i j : Fin (n + 2 * w)) :
    0 ≤ orderedCompletionVariance hSize θ i j := by
  unfold orderedCompletionVariance
  split_ifs <;> first | positivity | exact scalar_recurrence_noise_variance_nonneg θ _ _

theorem ordered_completion_variance_left {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i j : Fin (n + 2 * w))
    (hi : i.val < m) (hj : j.val < 2 * w) : orderedCompletionVariance hSize θ i j = (2 * w : ℝ)⁻¹ := by
  simp only [orderedCompletionVariance, dif_pos hi, if_pos hj]

theorem ordered_completion_variance_middle {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i j : Fin (n + 2 * w))
    (hiM : m ≤ i.val) (hiN : i.val < m + n) :
    orderedCompletionVariance hSize θ i j = scalarRecurrenceNoiseVariance θ ⟨i.val - m, by omega⟩ j := by
  simp only [orderedCompletionVariance, dif_neg (by omega : ¬i.val < m), dif_pos hiN]

theorem ordered_completion_variance_right {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i j : Fin (n + 2 * w))
    (hi : m + n ≤ i.val) (hj : n ≤ j.val) : orderedCompletionVariance hSize θ i j = (2 * w : ℝ)⁻¹ := by
  simp only [orderedCompletionVariance, dif_neg (by omega : ¬i.val < m), dif_neg (by omega : ¬i.val < m + n), if_pos hj]

end PeriodicBands
