module

public import PeriodicBands.ComplexShiftedEnergy
public import PeriodicBands.SingularHilbertSchmidtQuantile
public import PeriodicBands.SingularValueCompositionBounds

/-! # Actual shifted original matrices have the required energy budget

Only the finite second moments of the original entries and the bounded
operator norm of the deterministic mean are used.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_shifted_energy_expectation_of_total_variance {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    (D : Matrix (Fin m) (Fin w) ℂ) {V C : ℝ}
    (hVariance : (∑ i, ∑ j, ‖θ i j‖ ^ 2 / w) ≤ V) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, (∑ i, ∑ j, ‖(complexRectangularNoise θ x + D) i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        2 * V + 2 * (w : ℝ) * C ^ 2 := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hNoise : Integrable (fun x => ∑ i, ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2) ν :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => complex_noise_entry_square_integrable laws θ i j))
  have hIntBound := (hNoise.const_mul 2).add (integrable_const (2 * (∑ i, ∑ j, ‖D i j‖ ^ 2)))
  have h := integral_mono (complex_shifted_energy_integrable laws θ D) hIntBound
    (fun x => matrix_entry_energy_shift_bound (complexRectangularNoise θ x) D)
  change (∫ x, (∑ i, ∑ j, ‖(complexRectangularNoise θ x + D) i j‖ ^ 2) ∂ν) ≤
    ∫ x, (2 * (∑ i, ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2) +
      2 * (∑ i, ∑ j, ‖D i j‖ ^ 2)) ∂ν at h
  rw [integral_add (hNoise.const_mul 2) (integrable_const _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hMean := (matrix_entry_energy_le_operator_norm D).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg D) hD 2) (Nat.cast_nonneg _))
  simp only [Fintype.card_fin] at hMean
  have hNoiseMean := (complex_noise_energy_expectation laws θ).trans_le hVariance
  nlinarith

theorem complex_shifted_energy_expectation_bound {m w : ℕ} (hw : 0 < w)
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    (D : Matrix (Fin m) (Fin w) ℂ) {B C : ℝ}
    (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, (∑ i, ∑ j, ‖(complexRectangularNoise θ x + D) i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        2 * (m : ℝ) * B + 2 * (w : ℝ) * C ^ 2 := by
  have hVariance : (∑ i, ∑ j, ‖θ i j‖ ^ 2 / w) ≤ (m : ℝ) * B := by
    rw [← complex_noise_energy_expectation laws θ]
    exact complex_noise_energy_expectation_bound hw laws θ hθ
  simpa only [mul_assoc] using
    complex_shifted_energy_expectation_of_total_variance laws θ D hVariance hC hD

end PeriodicBands
