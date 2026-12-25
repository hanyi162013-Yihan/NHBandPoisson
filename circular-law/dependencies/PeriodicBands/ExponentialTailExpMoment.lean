module

public import PeriodicBands.QuadraticTailMeanBudget

/-! # A uniform exponential tail gives a quantitative exponential absolute moment -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem exponential_tail_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    {C a : ℝ} (hC : 1 ≤ C) (ha : 0 < a)
    (hTail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ C * Real.exp (-a * t)) :
    Integrable (fun x => Real.exp (a * f x / 2)) μ ∧
      (∫ x, Real.exp (a * f x / 2) ∂μ) ≤ 1 + C := by
  apply quadratic_tail_integrable_mean_bound μ (fun x => Real.exp (a * f x / 2))
    (by fun_prop) (fun x => (Real.exp_pos _).le) (by linarith : 0 ≤ C)
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ht
  have hLog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hSub : {x | t ≤ Real.exp (a * f x / 2)} ⊆ {x | 2 / a * Real.log t ≤ f x} := by
    intro x hx
    change 2 / a * Real.log t ≤ f x
    have h := Real.log_le_log ht0 hx
    rw [Real.log_exp] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith
  have hMono := measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub
  have hT := hTail (2 / a * Real.log t) (by positivity)
  have hExp : Real.exp (-a * (2 / a * Real.log t)) = t ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos ht0]
    congr 1
    field_simp
  exact hMono.trans (by simpa only [hExp] using hT)

end PeriodicBands
