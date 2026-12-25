module

public import NHBandPoisson.DelocalizedEigenlinePowerMomentLimit

/-! The finite-width spherical correction is negligible at the
square-root dimension scale in the block-equidistribution regime. -/

@[expose] public section

noncomputable section

open Filter Function
open scoped Topology

namespace NHBandPoisson

theorem tendsto_blockCount_div_width_of_delocalizedBlockScale (W L : ℕ → ℕ)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop) :
    Tendsto (fun n ↦ (L n : ℝ) / ((W n : ℝ) + 1)) atTop (𝓝 0) := by
  let N n := (((((W n + 1) * L n) : ℕ) : ℝ))
  let w n := (W n : ℝ) + 1
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hLog := Real.tendsto_log_atTop.comp hNr
  have hBound : Tendsto (fun n ↦ (N n * Real.log (N n)) / w n ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div, N, w] using tendsto_inv_atTop_zero.comp hScale
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hBound
  filter_upwards [hLog.eventually_ge_atTop 1] with n hn
  have hw : 0 < w n := by dsimp [w]; positivity
  have hNn : 0 ≤ N n := Nat.cast_nonneg _
  have hEq : (L n : ℝ) / w n = N n / w n ^ 2 := by
    rw [show N n = w n * (L n : ℝ) by simp only [N, w, Nat.cast_mul, Nat.cast_add, Nat.cast_one]]
    field_simp
  change 1 ≤ Real.log (N n) at hn
  change (L n : ℝ) / w n ≤ _
  rw [hEq]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hNn hn) (sq_nonneg _)

theorem sqrt_dimension_div_width (W L : ℕ) (hW : 0 < W) :
    Real.sqrt (((W * L : ℕ) : ℝ)) / (W : ℝ) = Real.sqrt ((L : ℝ) / (W : ℝ)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [Nat.cast_mul, Real.sqrt_mul hW'.le, Real.sqrt_div (Nat.cast_nonneg _)]
  have hS : Real.sqrt (W : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hW').ne'
  field_simp
  rw [Real.sq_sqrt hW'.le, mul_comm]

theorem tendsto_sqrtDimension_sphericalPowerMomentMean_sub_factorial (W L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n : ℝ) / ((W n : ℝ) + 1)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ)) *
      (sphericalPowerMomentMean (W n) k - (k.factorial : ℝ))) atTop (𝓝 0) := by
  have hD := (tendsto_width_mul_sphericalPowerMomentMean_sub_factorial k).comp hW
  have hR : Tendsto (fun n ↦ Real.sqrt ((L n : ℝ) / ((W n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hRatio
  have h := hR.mul hD
  rw [zero_mul] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [← Nat.cast_one, ← Nat.cast_add, ← sqrt_dimension_div_width (W n + 1) (L n) (Nat.succ_pos _)]
  have hw : (((W n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp

end NHBandPoisson
