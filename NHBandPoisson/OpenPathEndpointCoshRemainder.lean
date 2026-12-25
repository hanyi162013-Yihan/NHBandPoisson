module

public import NHBandPoisson.OpenPathCompensatedTaylorScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The local quadratic remainder for the even endpoint exponential moment. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_abs_cosh_mul_sub_one_sub_quadratic_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), |Real.cosh (t * s) - 1 - (t ^ 2 / 2) * s ^ 2| ≤ ε * s ^ 2 := by
  let F (s : ℝ) := Real.cosh (t * s)
  have hF : ContDiff ℝ 2 F := Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hLinear (s : ℝ) : HasDerivAt (fun u : ℝ ↦ t * u) t s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
  have hD (s : ℝ) : HasDerivAt F (Real.sinh (t * s) * t) s :=
    (Real.hasDerivAt_cosh (t * s)).comp s (hLinear s)
  have hDeriv : deriv F = fun s ↦ Real.sinh (t * s) * t := funext fun s ↦ (hD s).deriv
  have hTwo : iteratedDeriv 2 F 0 = t ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hDeriv]
    have h := ((Real.hasDerivAt_sinh (t * (0 : ℝ))).comp 0 (hLinear 0)).mul_const t
    change deriv (fun s : ℝ ↦ Real.sinh (t * s) * t) 0 = t ^ 2
    simpa only [Function.comp_apply, mul_zero, Real.cosh_zero, one_mul, pow_two] using h.deriv
  have hTaylor (s : ℝ) : taylorWithinEval F 2 univ 0 s = 1 + (t ^ 2 / 2) * s ^ 2 := by
    rw [taylorWithinEval_succ F 1 univ 0 s, taylorWithinEval_succ F 0 univ 0 s, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_one, hDeriv, hTwo, F, smul_eq_mul]
    ring
  have hR : Tendsto (fun s ↦ (Real.cosh (t * s) - 1 - (t ^ 2 / 2) * s ^ 2) / s ^ 2) (𝓝 0) (𝓝 0) := by
    have h := Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hF.contDiffOn
    simp only [nhdsWithin_univ, sub_zero] at h
    refine h.congr fun s ↦ ?_
    rw [hTaylor]
    unfold F
    ring
  have h := (continuous_abs.tendsto (0 : ℝ)).comp hR
  rw [abs_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with s hs
  by_cases hs₀ : s = 0
  · simp [hs₀]
  change |(Real.cosh (t * s) - 1 - (t ^ 2 / 2) * s ^ 2) / s ^ 2| < ε at hs
  rw [abs_div, abs_of_nonneg (sq_nonneg s)] at hs
  exact ((div_lt_iff₀ (sq_pos_of_ne_zero hs₀)).mp hs).le

end NHBandPoisson
