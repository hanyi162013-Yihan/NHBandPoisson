module

public import PeriodicBands.ScalarFiniteRecurrenceMatrix
public import PeriodicBands.ComplexNoisePolynomialCutoff
public import PeriodicBands.MatchingGaussianCoefficients

/-! # The literal finite recurrence noise coefficient and its exact nonnegative variance, including all out-of-window zeros -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def complexScalarRecurrenceNoiseCoefficient {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ) :
    Matrix (Fin n) (Fin (n + 2 * w)) ℂ := fun i p =>
  if h : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w then
    θ i ⟨p.val - i.val, by omega⟩ / (Real.sqrt (2 * w + 1) : ℂ) else 0

def complexScalarRecurrenceNoiseVariance {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ) :
    Matrix (Fin n) (Fin (n + 2 * w)) ℝ := fun i p => ‖complexScalarRecurrenceNoiseCoefficient θ i p‖ ^ 2

theorem complex_scalar_recurrence_noise_variance_nonneg {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    (i : Fin n) (p : Fin (n + 2 * w)) : 0 ≤ complexScalarRecurrenceNoiseVariance θ i p := sq_nonneg _

theorem complex_scalar_recurrence_noise_variance_in_window {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    (i : Fin n) (p : Fin (n + 2 * w)) (hWindow : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w) :
    complexScalarRecurrenceNoiseVariance θ i p = ‖θ i ⟨p.val - i.val, by omega⟩‖ ^ 2 / (2 * w + 1 : ℝ) := by
  simp only [complexScalarRecurrenceNoiseVariance, complexScalarRecurrenceNoiseCoefficient, dif_pos hWindow,
    norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * w + 1)]

theorem complex_scalar_recurrence_noise_variance_outside {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    (i : Fin n) (p : Fin (n + 2 * w)) (hWindow : ¬(i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w)) :
    complexScalarRecurrenceNoiseVariance θ i p = 0 := by
  simp only [complexScalarRecurrenceNoiseVariance, complexScalarRecurrenceNoiseCoefficient, dif_neg hWindow, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

theorem complex_scalar_recurrence_noise_variance_band_lower {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    {ell : ℝ} (hθ : ∀ i j, ell ^ 2 ≤ ‖θ i j‖ ^ 2) :
    ∀ i p, i.val ≤ p.val → p.val ≤ i.val + 2 * w →
      ell ^ 2 / (2 * w + 1 : ℝ) ≤ complexScalarRecurrenceNoiseVariance θ i p := by
  intro i p hi hp
  rw [complex_scalar_recurrence_noise_variance_in_window θ i p ⟨hi, hp⟩]
  exact div_le_div_of_nonneg_right (hθ _ _) (by positivity)

theorem complex_scalar_recurrence_noise_variance_entry_upper {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ C) :
    ∀ i p, complexScalarRecurrenceNoiseVariance θ i p ≤ C / (2 * w + 1 : ℝ) := by
  intro i p
  by_cases hWindow : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w
  · rw [complex_scalar_recurrence_noise_variance_in_window θ i p hWindow]
    exact div_le_div_of_nonneg_right (hθ _ _) (by positivity)
  · rw [complex_scalar_recurrence_noise_variance_outside θ i p hWindow]
    positivity

end PeriodicBands
