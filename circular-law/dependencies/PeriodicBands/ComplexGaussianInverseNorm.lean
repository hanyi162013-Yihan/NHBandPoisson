module

public import PeriodicBands.ComplexGaussianNormSmallBall
public import PeriodicBands.QuadraticTailMeanBudget

/-! # A dimension-uniform inverse norm moment for the actual complex Gaussian vector -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem standard_complex_gaussian_scaled_inverse_norm_tail {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 1 ≤ t) :
    (standardComplexGaussian d).real {x | t ≤ Real.sqrt (d : ℝ) * ‖x‖⁻¹} ≤
      Real.exp 1 * t ^ (-2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hδ : 0 < t⁻¹ := inv_pos.mpr ht0
  have hSub : {x : EuclideanSpace ℂ (Fin d) | t ≤ Real.sqrt (d : ℝ) * ‖x‖⁻¹} ⊆
      {x | ‖x‖ ≤ t⁻¹ * Real.sqrt (d : ℝ)} := by
    intro x hx
    change t ≤ Real.sqrt (d : ℝ) * ‖x‖⁻¹ at hx
    change ‖x‖ ≤ t⁻¹ * Real.sqrt (d : ℝ)
    by_cases hn : ‖x‖ = 0
    · simp only [hn, inv_zero, mul_zero] at hx
      linarith
    · have hn0 : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      rw [← div_eq_mul_inv] at hx
      have hMul := (le_div_iff₀ hn0).mp hx
      have hNorm : ‖x‖ ≤ Real.sqrt (d : ℝ) / t := (le_div_iff₀ ht0).mpr (by simpa only [mul_comm] using hMul)
      simpa only [div_eq_mul_inv, mul_comm] using hNorm
  calc
    _ ≤ (standardComplexGaussian d).real {x | ‖x‖ ≤ t⁻¹ * Real.sqrt (d : ℝ)} :=
      measureReal_mono (h₂ := measure_ne_top _ _) hSub
    _ ≤ Real.exp 1 * (t⁻¹) ^ 2 := standard_complex_gaussian_norm_uniform_smallBall hd hδ
    _ = _ := by rw [Real.rpow_neg ht0.le, Real.rpow_two, inv_pow]

theorem standard_complex_gaussian_scaled_inverse_norm_mean {d : ℕ} (hd : 0 < d) :
    Integrable (fun x : EuclideanSpace ℂ (Fin d) => Real.sqrt (d : ℝ) * ‖x‖⁻¹) (standardComplexGaussian d) ∧
      (∫ x : EuclideanSpace ℂ (Fin d), Real.sqrt (d : ℝ) * ‖x‖⁻¹ ∂standardComplexGaussian d) ≤ 1 + Real.exp 1 := by
  exact quadratic_tail_integrable_mean_bound (standardComplexGaussian d) _ (by fun_prop)
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
    (Real.exp_pos _).le (fun t ht => standard_complex_gaussian_scaled_inverse_norm_tail hd ht)

theorem standard_complex_gaussian_inverse_norm_mean {d : ℕ} (hd : 0 < d) :
    Integrable (fun x : EuclideanSpace ℂ (Fin d) => ‖x‖⁻¹) (standardComplexGaussian d) ∧
      (∫ x : EuclideanSpace ℂ (Fin d), ‖x‖⁻¹ ∂standardComplexGaussian d) ≤
        (1 + Real.exp 1) / Real.sqrt (d : ℝ) := by
  have hRoot : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hScaled := standard_complex_gaussian_scaled_inverse_norm_mean hd
  have hInt : Integrable (fun x : EuclideanSpace ℂ (Fin d) => ‖x‖⁻¹) (standardComplexGaussian d) := by
    convert hScaled.1.const_mul (Real.sqrt (d : ℝ))⁻¹ using 1
    ext x
    rw [← mul_assoc, inv_mul_cancel₀ hRoot.ne', one_mul]
  refine ⟨hInt, ?_⟩
  rw [integral_const_mul] at hScaled
  apply (le_div_iff₀ hRoot).mpr
  simpa only [mul_comm] using hScaled.2

end PeriodicBands
