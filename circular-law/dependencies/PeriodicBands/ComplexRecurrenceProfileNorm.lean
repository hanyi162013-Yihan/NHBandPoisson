module

public import PeriodicBands.ComplexScalarRecurrenceSecondMomentProfile
public import PeriodicBands.ScalarRecurrenceVarianceRowSum
public import PeriodicBands.ScalarRecurrenceTilt

/-! # Recurrence activities depend only on the moduli of the complex amplitudes -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem complex_recurrence_noise_variance_eq_norm {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) :
    complexScalarRecurrenceNoiseVariance θ = scalarRecurrenceNoiseVariance (fun i j => ‖θ i j‖) := by
  ext i p
  by_cases h : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w
  · rw [complex_scalar_recurrence_noise_variance_in_window θ i p h,
      scalar_recurrence_noise_variance_in_window _ i p h]
  · rw [complex_scalar_recurrence_noise_variance_outside θ i p h,
      scalar_recurrence_noise_variance_outside _ i p h]

theorem complex_recurrence_second_moment_profile_eq_norm {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    complexScalarRecurrenceSecondMomentProfile θ z =
      scalarRecurrenceSecondMomentProfile (fun i j => ‖θ i j‖) z := by
  unfold complexScalarRecurrenceSecondMomentProfile scalarRecurrenceSecondMomentProfile
  rw [complex_recurrence_noise_variance_eq_norm]

theorem complex_recurrence_noise_variance_row_sum {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (i : Fin n) :
    (∑ p, complexScalarRecurrenceNoiseVariance θ i p) =
      ∑ k, ‖θ i k‖ ^ 2 / (2 * w + 1 : ℝ) := by
  rw [complex_recurrence_noise_variance_eq_norm]
  exact scalar_recurrence_noise_variance_row_sum _ i

theorem complex_recurrence_tilted_row_uniform_bound {w n : ℕ} (hw : 0 < w)
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    {a U R : ℝ} (ha : 0 < a) (hBand : a ≤ (2 * w + 1 : ℕ))
    (hθ : ∀ i k, ‖θ i k‖ ^ 2 ≤ U ^ 2) (hz : ‖z‖ ≤ R) (i : Fin n) :
    (∑ p, complexScalarRecurrenceSecondMomentProfile θ z i p *
      Real.exp (-a * ((i.val : ℝ) + (2 * w : ℕ) - p.val) / (2 * w + 1 : ℕ))) ≤
      U ^ 2 * Real.exp 1 / a + R ^ 2 * Real.exp (-a / 3) := by
  rw [complex_recurrence_second_moment_profile_eq_norm]
  exact scalar_recurrence_tilted_row_uniform_bound hw _ z ha hBand hθ hz i

end PeriodicBands
