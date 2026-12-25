module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A polynomial upper bound for joint failure survives conditioning
whose probability is bounded below by a slower inverse power. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_cond_real_zero_of_polynomial_bounds {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) (hN₀ : ∀ n, 0 < N n)
    {S B : ∀ n, Set (Ω n)} (hS : ∀ n, MeasurableSet (S n))
    {C c A : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hNum : ∀ᶠ n in atTop, (μ n).real (S n ∩ B n) ≤ C * N n ^ (-(A + 1)))
    (hFloor : ∀ᶠ n in atTop, c * N n ^ (-A) ≤ (μ n).real (S n)) :
    Tendsto (fun n ↦ (cond (μ n) (S n)).real (B n)) atTop (𝓝 0) := by
  have hRate : Tendsto (fun n ↦ (C / c) * N n ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop one_pos).comp hN).const_mul (C / c)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hRate
  filter_upwards [hNum, hFloor] with n hn hFn
  have hPosS : 0 < c * N n ^ (-A) := mul_pos hc (Real.rpow_pos_of_pos (hN₀ n) _)
  rw [measureReal_def, cond_apply (hS n), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul]
  calc
    _ ≤ (C * N n ^ (-(A + 1))) / (c * N n ^ (-A)) := div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg (hN₀ n).le _)) hn hPosS hFn
    _ = _ := by
      rw [mul_div_mul_comm, ← Real.rpow_sub (hN₀ n)]
      congr 2
      ring

end NHBandPoisson
