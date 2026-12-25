module

public import NHBandPoisson.OpenPathCompensatedQuantitativeTV
public import NHBandPoisson.OpenPathCompensatedBrownianLimit

/-! An explicit growing-length window for the nonlinear compensated open law. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

/-- The nonlinear increments at square-root-width scale approach the exact
open Gaussian when the number of increments is little-oh of the cube
root of the width. -/
theorem tendsto_tvDist_openPathCompensatedGibbs_of_cubeRootWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (1 / 3 : ℝ)) atTop (𝓝 0))
    (hGap : ∀ n, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W n))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let hI (n : ℕ) :=
      integrable_openPathCompensatedGibbsDensity hq hq' hr hr' (hW n) (hGap n) (hH n) (hLip n)
    Tendsto (fun n ↦ tvDist
      ((openPathCompensatedGibbsProbabilityLaw q r (W n) (H n) (hH n) (hI n)).map
        (fun x i ↦ Real.sqrt (W n) * x i) : Measure (Fin (k n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  intro hI
  obtain ⟨A, hA, B, hB, hTV⟩ := exists_scaledOpenPathCompensated_tvDist_le_ball hq hq' hr hr'
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let U (n : ℕ) := (W n) ^ (1 / 3 : ℝ)
  let α (n : ℕ) := Real.sqrt (Real.sqrt (M n / U n))
  let R (n : ℕ) := α n / U n
  let C := openPathCoercivityConstant q
  let d (n : ℕ) := W n * A * (R n) ^ 3 + L * M n * R n
  let E (n : ℕ) := U n * (α n) ^ 2
  let D (n : ℕ) := C / 2 * E n - B * M n
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hM (n : ℕ) : 0 ≤ M n := Nat.cast_nonneg _
  have hMlim : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hU₁ (n : ℕ) : 1 ≤ U n := Real.one_le_rpow (hW n) (by norm_num)
  have hU (n : ℕ) : 0 < U n := zero_lt_one.trans_le (hU₁ n)
  have hU₃ (n : ℕ) : (U n) ^ 3 = W n := by
    unfold U
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hW n))]
    norm_num
  have hRatio : Tendsto (fun n ↦ M n / U n) atTop (𝓝 0) := hScale
  have hUlim : Tendsto U atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hMlim
    filter_upwards [hRatio.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (div_le_one (hU n)).mp hn.le
  have hUwidth : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hUlim
    rw [← hU₃ n]
    exact le_self_pow₀ (hU₁ n) (by norm_num)
  have hGap' : ∀ᶠ n in atTop, L ≤ C / 4 * Real.sqrt (W n) := by
    have hS := (Real.tendsto_sqrt_atTop.comp hUwidth)
    exact (hS.const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop L
  have hα (n : ℕ) : 0 ≤ α n := Real.sqrt_nonneg _
  have hAlpha : Tendsto α atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ Real.sqrt (M n / U n)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto _).comp hRatio
    have h₂ : Tendsto α atTop (𝓝 (Real.sqrt (Real.sqrt 0))) :=
      (Real.continuous_sqrt.tendsto _).comp h₁
    simpa only [Real.sqrt_zero] using h₂
  have hR₁ : ∀ᶠ n in atTop, R n ≤ 1 := by
    filter_upwards [hAlpha.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (div_le_one (hU n)).mpr (hn.le.trans (hU₁ n))
  have hαM (n : ℕ) : (α n) ^ 2 * E n = M n := by
    have h₁ : (α n) ^ 2 = Real.sqrt (M n / U n) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h₂ : (Real.sqrt (M n / U n)) ^ 2 = M n / U n :=
      Real.sq_sqrt (div_nonneg (hM n) (hU n).le)
    unfold E
    rw [h₁, show Real.sqrt (M n / U n) * (U n * Real.sqrt (M n / U n)) =
      U n * (Real.sqrt (M n / U n)) ^ 2 by ring, h₂]
    field_simp [(hU n).ne']
  have hE₀ (n : ℕ) : 0 ≤ E n := mul_nonneg (hU n).le (sq_nonneg _)
  have hα₂ : Tendsto (fun n ↦ (α n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hAlpha.pow 2
  have hElim : Tendsto E atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hMlim
    filter_upwards [hα₂.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    rw [← hαM n]
    exact mul_le_of_le_one_left (hE₀ n) hn.le
  have hDlim : Tendsto D atTop atTop := by
    have hA₀ : Tendsto (fun n ↦ B * (α n) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hα₂.const_mul B
    refine tendsto_atTop_mono' _ ?_ (hElim.const_mul_atTop (by positivity : 0 < C / 4))
    filter_upwards [hA₀.eventually (Iio_mem_nhds (by positivity : 0 < C / 4))] with n hn
    have h := mul_le_mul_of_nonneg_right hn.le (hE₀ n)
    rw [mul_assoc, hαM n] at h
    change C / 4 * E n ≤ C / 2 * E n - B * M n
    linarith only [h]
  have hWR₂ (n : ℕ) : W n * (R n) ^ 2 = E n := by
    rw [← hU₃]
    unfold R E
    field_simp [(hU n).ne']
  have hWR₃ (n : ℕ) : W n * (R n) ^ 3 = (α n) ^ 3 := by
    rw [← hU₃]
    unfold R
    field_simp [(hU n).ne']
  have hTa : Tendsto d atTop (𝓝 0) := by
    have hCubic : Tendsto (fun n ↦ A * (α n) ^ 3) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using (hAlpha.pow 3).const_mul A
    have hLinear : Tendsto (fun n ↦ L * ((M n / U n) * α n)) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using (hRatio.mul hAlpha).const_mul L
    have hSum : Tendsto (fun n ↦ A * (α n) ^ 3 + L * ((M n / U n) * α n)) atTop (𝓝 0) := by
      simpa only [add_zero] using hCubic.add hLinear
    refine hSum.congr fun n ↦ ?_
    unfold d R
    rw [show W n * A * (α n / U n) ^ 3 = A * (W n * (R n) ^ 3) by unfold R; ring, hWR₃]
    ring
  have hTb : Tendsto (fun n ↦ 2 * (Real.exp (d n) - 1)) atTop (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp hTa).sub_const 1
    simpa only [Function.comp_apply, Real.exp_zero, sub_self, mul_zero] using h.const_mul (2 : ℝ)
  have hTd : Tendsto (fun n ↦ 4 * Real.exp (-(D n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hDlim)
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (4 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    (by simpa only [add_zero] using hTb.add hTd)
  filter_upwards [hGap', hR₁] with n hn hnR
  have hSInt := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr'
    (hW n) (hGap n) (hH n) (hLip n)
  rw [openPathCompensatedGibbsProbabilityLaw_map_scale q r (W n) (zero_lt_one.trans_le (hW n))
    (H n) (hH n) (hI n) hSInt]
  have h := hTV (hW n) hL (div_nonneg (hα n) (hU n).le) hnR hn (H n) (hH n) (hLip n)
  dsimp only at h
  change _ ≤ 2 * (Real.exp (d n) - 1) + 4 * Real.exp (B * M n - (C / 2) * W n * (R n) ^ 2) at h
  rw [mul_assoc, hWR₂, show B * M n - C / 2 * E n = -D n by unfold D; ring] at h
  exact h

/-- The cube-root-width window gives the Brownian limit for the nonlinear
compensated cumulative path, with both endpoint terms in the energy. -/
theorem tendsto_openPathCompensatedGibbsPathLaw_of_cubeRootWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (1 / 3 : ℝ)) atTop (𝓝 0))
    (hGap : ∀ n, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W n))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let hI (n : ℕ) :=
      integrable_openPathCompensatedGibbsDensity hq hq' hr hr' (hW n) (hGap n) (hH n) (hLip n)
    Tendsto (fun n ↦ openPathCompensatedGibbsPathLaw q r (W n) (H n) (hH n) (hI n))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  intro hI
  let P (n : ℕ) := (openPathCompensatedGibbsProbabilityLaw q r (W n) (H n) (hH n) (hI n)).map
    (fun x i ↦ Real.sqrt (W n) * x i)
  have hTV := tendsto_tvDist_openPathCompensatedGibbs_of_cubeRootWidth hq hq' hr hr' hL k hk W hW hScale
    hGap H hH hLip
  exact (tendsto_openPathInterpolatedLaw_of_tvDist hq (by linarith only [hq']) k hk P hTV).congr fun n ↦
    (openPathCompensatedGibbsPathLaw_eq_map_scaled q r (W n) (zero_le_one.trans (hW n))
      (H n) (hH n) (hI n)).symm

end NHBandPoisson
