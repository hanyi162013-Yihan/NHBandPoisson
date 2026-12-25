module

public import PeriodicBands.ComplexNoisePolynomialCutoff
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The augmented energy of one original finite-variance row has its exact first moment -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def complexAugmentedRowEnergy {w : ℕ} (θ : Fin w → ℂ) (x : Fin w → ℂ) : ℝ :=
  1 + ∑ j, (‖θ j‖ ^ 2 / w) * ‖x j‖ ^ 2

theorem complex_augmented_row_energy_nonnegative {w : ℕ} (θ x : Fin w → ℂ) :
    0 ≤ complexAugmentedRowEnergy θ x := by
  exact add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)))

theorem complex_augmented_row_energy_integrable {w : ℕ} (laws : Fin w → CenteredUnitLaw)
    (θ : Fin w → ℂ) :
    Integrable (complexAugmentedRowEnergy θ) (Measure.pi (fun j => (laws j).law)) := by
  apply (integrable_const (1 : ℝ)).add
  apply integrable_finsetSum
  intro j _
  exact ((measurePreserving_eval (fun j => (laws j).law) j).integrable_comp_of_integrable
    (laws j).square_integrable).const_mul (‖θ j‖ ^ 2 / w)

theorem complex_augmented_row_energy_mean {w : ℕ} (laws : Fin w → CenteredUnitLaw)
    (θ : Fin w → ℂ) :
    (∫ x, complexAugmentedRowEnergy θ x ∂Measure.pi (fun j => (laws j).law)) =
      1 + ∑ j, ‖θ j‖ ^ 2 / w := by
  let μ := Measure.pi (fun j => (laws j).law)
  have hInt (j : Fin w) : Integrable (fun x : Fin w → ℂ => ‖x j‖ ^ 2) μ :=
    (measurePreserving_eval (fun j => (laws j).law) j).integrable_comp_of_integrable (laws j).square_integrable
  have hMean (j : Fin w) : (∫ x, ‖x j‖ ^ 2 ∂μ) = 1 := by
    have h := integral_comp_measurePreserving (measurePreserving_eval (fun j => (laws j).law) j)
      (g := fun y : ℂ => ‖y‖ ^ 2) (by fun_prop)
    simp only [Function.comp_def, Function.eval] at h
    exact h.trans (laws j).variance
  change (∫ x, (1 + ∑ j, (‖θ j‖ ^ 2 / w) * ‖x j‖ ^ 2) ∂μ) = _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => (hInt j).const_mul _)),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun j _ => (hInt j).const_mul _)]
  simp only [integral_const_mul, hMean, mul_one]

theorem complex_augmented_row_energy_eq_noise_row {m w : ℕ}
    (θ x : Fin m → Fin w → ℂ) (i : Fin m) :
    complexAugmentedRowEnergy (θ i) (x i) = 1 + ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2 := by
  unfold complexAugmentedRowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [complexRectangularNoise, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg w)]
  ring

end PeriodicBands
