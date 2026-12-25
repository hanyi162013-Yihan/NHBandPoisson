module

public import PeriodicBands.ComplexCoefficientProfileC10
public import PeriodicBands.ComplexRecurrenceProfileNorm
public import PeriodicBands.CompletionAmbientWeights
public import PeriodicBands.OrderedCompletionRegionEntries

/-! # The literal completion's complex noise coefficients have exactly the previously calibrated variance geometry -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

def orderedComplexCompletionCoefficient {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) : Matrix (Fin (n + 2 * w)) (Fin (n + 2 * w)) ℂ := fun i j =>
  if hLeft : i.val < m then
    if j.val < 2 * w then (Real.sqrt (2 * w : ℝ) : ℂ)⁻¹ else 0
  else if hMid : i.val < m + n then
    complexScalarRecurrenceNoiseCoefficient θ (⟨i.val - m, by omega⟩ : Fin n) j
  else if n ≤ j.val then (Real.sqrt (2 * w : ℝ) : ℂ)⁻¹ else 0

theorem complex_boundary_coefficient_square (d : ℕ) :
    ‖(Real.sqrt (d : ℝ) : ℂ)⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg d)]

theorem ordered_complex_completion_coefficient_variance {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) :
    (fun i j => ‖orderedComplexCompletionCoefficient hSize θ i j‖ ^ 2) =
      orderedCompletionVariance hSize (fun i j => ‖θ i j‖) := by
  funext i j
  unfold orderedComplexCompletionCoefficient orderedCompletionVariance
  split_ifs
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using complex_boundary_coefficient_square (2 * w)
  · simp
  · have h := congrArg (fun V => V (⟨i.val - m, by omega⟩ : Fin n) j)
      (complex_recurrence_noise_variance_eq_norm θ)
    exact h
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using complex_boundary_coefficient_square (2 * w)
  · simp

theorem coefficient_ambient_norm_eq_profile {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    ‖coefficientAmbientWeights K i j‖ = profileAmbientWeights (fun i j => ‖K i j‖ ^ 2) i j := by
  simp only [coefficientAmbientWeights, profileAmbientWeights, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

theorem ordered_complex_completion_ambient_weight_norm {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (i j : Fin (n + 2 * w)) :
    ‖coefficientAmbientWeights (orderedComplexCompletionCoefficient hSize θ) i j‖ =
      profileAmbientWeights (orderedCompletionVariance hSize (fun i j => ‖θ i j‖)) i j := by
  rw [coefficient_ambient_norm_eq_profile, ordered_complex_completion_coefficient_variance]

theorem ordered_complex_completion_left_coefficient {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (i : Fin m) (j : Fin (n + 2 * w)) :
    orderedComplexCompletionCoefficient hSize θ (completionRowOrder hSize (Sum.inl i)) j =
      if j.val < 2 * w then (Real.sqrt (2 * w : ℝ) : ℂ)⁻¹ else 0 := by
  rw [orderedComplexCompletionCoefficient, dif_pos (by rw [completion_row_order_left]; exact i.isLt)]

theorem ordered_complex_completion_original_coefficient {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (i : Fin n) (j : Fin (n + 2 * w)) :
    orderedComplexCompletionCoefficient hSize θ (completionRowOrder hSize (Sum.inr (Sum.inl i))) j =
      complexScalarRecurrenceNoiseCoefficient θ i j := by
  rw [orderedComplexCompletionCoefficient,
    dif_neg (by rw [completion_row_order_original]; omega),
    dif_pos (by rw [completion_row_order_original]; have := i.isLt; omega)]
  congr 2
  simp only [completion_row_order_original]
  omega

theorem ordered_complex_completion_right_coefficient {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (i : Fin r) (j : Fin (n + 2 * w)) :
    orderedComplexCompletionCoefficient hSize θ (completionRowOrder hSize (Sum.inr (Sum.inr i))) j =
      if n ≤ j.val then (Real.sqrt (2 * w : ℝ) : ℂ)⁻¹ else 0 := by
  rw [orderedComplexCompletionCoefficient,
    dif_neg (by rw [completion_row_order_right]; omega),
    dif_neg (by rw [completion_row_order_right]; omega)]

end PeriodicBands
