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
open Gaussian when the number of increments is little-oh of the fifth
root of the width. -/
theorem tendsto_tvDist_openPathCompensatedGibbs_of_fifthRootWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (1 / 5 : ℝ)) atTop (𝓝 0))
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
  obtain ⟨A, hA, B, hB, hTV⟩ := exists_scaledOpenPathCompensated_tvDist_le hq hq' hr hr'
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let U (n : ℕ) := (W n) ^ (1 / 5 : ℝ)
  let R (n : ℕ) := ((U n) ^ 2)⁻¹
  let C := openPathCoercivityConstant q
  let d (n : ℕ) := W n * A * M n * (R n) ^ 3 + L * M n * R n
  let A' (n : ℕ) := (A + L) * (M n / U n)
  let D (n : ℕ) := C / 2 * U n - B * M n
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hM (n : ℕ) : 0 ≤ M n := Nat.cast_nonneg _
  have hMlim : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hU₁ (n : ℕ) : 1 ≤ U n := Real.one_le_rpow (hW n) (by norm_num)
  have hU (n : ℕ) : 0 < U n := zero_lt_one.trans_le (hU₁ n)
  have hU₅ (n : ℕ) : (U n) ^ 5 = W n := by
    unfold U
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hW n))]
    norm_num
  have hR₁ (n : ℕ) : R n ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (hU₁ n))
  have hRatio : Tendsto (fun n ↦ M n / U n) atTop (𝓝 0) := hScale
  have hUlim : Tendsto U atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hMlim
    filter_upwards [hRatio.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (div_le_one (hU n)).mp hn.le
  have hUwidth : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hUlim
    rw [← hU₅ n]
    exact le_self_pow₀ (hU₁ n) (by norm_num)
  have hGap' : ∀ᶠ n in atTop, L ≤ C / 4 * Real.sqrt (W n) := by
    have hS := (Real.tendsto_sqrt_atTop.comp hUwidth)
    exact (hS.const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop L
  have hDlim : Tendsto D atTop atTop := by
    have hA₀ : Tendsto (fun n ↦ B * (M n / U n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hRatio.const_mul B
    refine tendsto_atTop_mono' _ ?_ (hUlim.const_mul_atTop (by positivity : 0 < C / 4))
    filter_upwards [hA₀.eventually (Iio_mem_nhds (by positivity : 0 < C / 4))] with n hn
    change B * (M n / U n) < C / 4 at hn
    rw [← mul_div_assoc] at hn
    have h := (div_lt_iff₀ (hU n)).mp hn
    change C / 4 * U n ≤ C / 2 * U n - B * M n
    linarith only [h]
  have hBound (n : ℕ) : d n ≤ A' n := by
    have hWR : W n * (R n) ^ 3 = (U n)⁻¹ := by
      rw [← hU₅]
      unfold R
      field_simp [(hU n).ne']
    have hR : R n ≤ (U n)⁻¹ := by
      exact (inv_le_inv₀ (pow_pos (hU n) 2) (hU n)).mpr
        (le_self_pow₀ (hU₁ n) (by norm_num))
    have hLM : 0 ≤ L * M n := mul_nonneg hL (hM n)
    unfold d A'
    rw [show W n * A * M n * R n ^ 3 = A * M n * (W n * R n ^ 3) by ring, hWR]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hLM)).trans_eq (by ring)
  have hWR₂ (n : ℕ) : W n * (R n) ^ 2 = U n := by
    rw [← hU₅]
    unfold R
    field_simp [(hU n).ne']
  have hTa : Tendsto A' atTop (𝓝 0) := by simpa only [mul_zero] using hRatio.const_mul (A + L)
  have hTb : Tendsto (fun n ↦ 2 * (Real.exp (A' n) - 1)) atTop (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp hTa).sub_const 1
    simpa only [Function.comp_apply, Real.exp_zero, sub_self, mul_zero] using h.const_mul (2 : ℝ)
  have hTd : Tendsto (fun n ↦ 4 * Real.exp (-(D n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hDlim)
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (4 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    (by simpa only [add_zero] using hTb.add hTd)
  filter_upwards [hGap'] with n hn
  have hSInt := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr'
    (hW n) (hGap n) (hH n) (hLip n)
  rw [openPathCompensatedGibbsProbabilityLaw_map_scale q r (W n) (zero_lt_one.trans_le (hW n))
    (H n) (hH n) (hI n) hSInt]
  have h := hTV (hW n) hL (show 0 ≤ R n by unfold R; positivity) (hR₁ n) hn (H n) (hH n) (hLip n)
  dsimp only at h
  change _ ≤ 2 * (Real.exp (d n) - 1) + 4 * Real.exp (B * M n - (C / 2) * W n * (R n) ^ 2) at h
  rw [mul_assoc, hWR₂, show B * M n - C / 2 * U n = -D n by unfold D; ring] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (hBound n)) _) (by norm_num)) le_rfl)

/-- The fifth-root-width window gives the Brownian limit for the nonlinear
compensated cumulative path, with both endpoint terms in the energy. -/
theorem tendsto_openPathCompensatedGibbsPathLaw_of_fifthRootWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (1 / 5 : ℝ)) atTop (𝓝 0))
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
  have hTV := tendsto_tvDist_openPathCompensatedGibbs_of_fifthRootWidth hq hq' hr hr' hL k hk W hW hScale
    hGap H hH hLip
  exact (tendsto_openPathInterpolatedLaw_of_tvDist hq (by linarith only [hq']) k hk P hTV).congr fun n ↦
    (openPathCompensatedGibbsPathLaw_eq_map_scaled q r (W n) (zero_le_one.trans (hW n))
      (H n) (hH n) (hI n)).symm

end NHBandPoisson
