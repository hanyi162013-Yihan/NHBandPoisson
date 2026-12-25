module

public import NHBandPoisson.OpenKernelTwoFifthsSqrtWidth
public import NHBandPoisson.OpenPathCompensatedThreeFifthsWidth

/-! The actual row-deleted open path has the Gaussian and Brownian limits
for (M=o(W^{3/5})). -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let a := 2 * (1 - q) / 9
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let c₀ := a / 16
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let c (n : ℕ) := Real.exp (-openPathSignedErrorCenter q q (W n) (T n) (H n))
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let Z (n : ℕ) := ∫ x, g n x
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hRatio : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) :=
    tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hTW : Tendsto (fun n ↦ T n ^ 2 / W n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (8 : ℕ) ≠ 0)) hTL)).congr ?_
    intro n
    change (T n ^ 8)⁻¹ = T n ^ 2 / W n
    rw [← openPathTenthRootCutoff_pow_ten (hWp n).le]
    change (T n ^ 8)⁻¹ = T n ^ 2 / T n ^ 10
    field_simp [(hT n).ne']
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (x y : Fin (m n + 1) → ℝ) : |H n x - H n y| ≤ 76516 * ∑ i, |x i - y i| := by
    unfold H openKernelWideClippedLogPrefactor
    split_ifs with h
    · exact abs_openKernelClippedLogPrefactor_sub_le h (z n) x y
    · simp only [sub_self, abs_zero]
      positivity
  obtain ⟨hClip, hGauge⟩ := tendsto_openPathCompensatedDensity_centered_of_threeFifthsWidth (q := q) (r := q)
    (by norm_num [q]) (by norm_num [q]) hq hq₂.le (by norm_num : (0 : ℝ) ≤ 76516)
    m W hW hWidth hScale H hH hLip
  have hgI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq hq₁ (m n)
  have hgM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q (m n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (hgM n) (hgI n) (fun _ ↦ Real.exp_pos _)
  obtain ⟨B, hB, hBound⟩ := exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_integral_le
  have hGap : ∀ᶠ n in atTop, 76516 ≤ (C / 4) * Real.sqrt (W n / 2) := by
    have hHalf : Tendsto (fun n ↦ W n / 2) atTop atTop :=
      (hWidth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun _ ↦ by ring)
    exact ((Real.tendsto_sqrt_atTop.comp hHalf).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop _
  have hDom : ∀ᶠ n in atTop, c₀ * T n ^ 2 + B * M n - (C / 4) * W n ≤ -(C / 8 * W n) := by
    have h := (hTW.const_mul c₀).add (hRatio.const_mul B)
    simp only [mul_zero, add_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < C / 8))] with n hn
    change c₀ * (T n ^ 2 / W n) + B * (M n / W n) < C / 8 at hn
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] at hn
    linarith only [(div_lt_iff₀ (hWp n)).mp hn]
  have hErr : Tendsto (fun n ↦ c n * ((∫ x, |f n x - d n x|) / Z n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hWidth.const_mul_atTop (by positivity : 0 < C / 8)))).const_mul (2 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Real.exp_pos _).le
      (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le)) ?_ h
    filter_upwards [hGap, hw.eventually_ge_atTop 100, hGauge, hDom] with n hL hwn hc hd
    have hh := hBound (w n) (m n) hwn (hz n) hL
    have hEq : H n = openKernelClippedLogPrefactor (w n) (z n) := by
      funext y
      simp [H, openKernelWideClippedLogPrefactor, hwn]
    have hh' : (∫ x, |f n x - d n x|) / Z n ≤ 2 * Real.exp (B * M n - C / 4 * W n) := by
      unfold d
      rw [hEq]
      exact hh
    calc
      _ ≤ Real.exp (c₀ * T n ^ 2) * (2 * Real.exp (B * M n - C / 4 * W n)) :=
        mul_le_mul hc hh' (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) (Real.exp_pos _).le
      _ = 2 * Real.exp (c₀ * T n ^ 2 + B * M n - C / 4 * W n) := by
        rw [mul_comm (Real.exp (c₀ * T n ^ 2)), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by norm_num)
  have h := (hErr.add hClip).const_mul (2 : ℝ)
  simp only [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ h
  filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop 76516]
    with n hL
  let F (x : Fin (m n + 1) → ℝ) := c n * f n x
  let D (x : Fin (m n + 1) → ℝ) := c n * d n x
  have hFp (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelTwoFifthsDensity_pos _ _ x
  have hfM : Measurable (f n) := measurable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hf : Integrable (f n) := integrable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hd : Integrable (d n) := integrable_scaledOpenPathCompensatedDensity hq hq₂ hq hq₂.le
    (hW n) hL (hH n) (by intro y; simpa only [Pi.zero_apply, sub_zero] using hLip n y 0)
  have hc : 0 < c n := Real.exp_pos _
  have hF : Integrable F := hf.const_mul _
  have hD : Integrable D := hd.const_mul _
  unfold scaledOpenPinnedKernelIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n),
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ (m n) (hgI n),
    ← normalizedPositiveDensityLaw_const_mul volume hfM hf hFp hc]
  have hTV := tvDist_normalizedPositiveDensityLaw_le volume (hfM.const_mul (c n)) (hgM n)
    hF (hgI n) (fun x ↦ mul_pos hc (hFp x)) (fun _ ↦ Real.exp_pos _)
  refine hTV.trans ?_
  have hFD : Integrable (fun x ↦ |F x - D x|) := (hF.sub hD).abs
  have hDG : Integrable (fun x ↦ |D x - g n x|) := (hD.sub (hgI n)).abs
  have hTriangle : (∫ x, |F x - g n x|) ≤ (∫ x, |F x - D x|) + ∫ x, |D x - g n x| := by
    rw [← integral_add hFD hDG]
    exact integral_mono (hF.sub (hgI n)).abs (hFD.add hDG) (fun x ↦ abs_sub_le _ _ _)
  have hRelation : (∫ x, |F x - D x|) = c n * ∫ x, |f n x - d n x| := by
    simp_rw [F, D, ← mul_sub, abs_mul, abs_of_pos hc]
    rw [integral_const_mul]
  rw [hRelation] at hTriangle
  change 2 * (∫ x, |F x - g n x|) / Z n ≤
    2 * (c n * ((∫ x, |f n x - d n x|) / Z n) + (∫ x, |D x - g n x|) / Z n)
  rw [← mul_div_assoc (c n), ← add_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTriangle (hZ n).le) (by norm_num)

theorem tendsto_openPinnedKernelLogMassPathLaw_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  have h := tendsto_openPathInterpolatedLaw_of_tvDist (q := 2 / 5) (by norm_num) (by norm_num) m hm
    (fun n ↦ scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n))
    (tendsto_tvDist_openPinnedKernelIncrementLaw_twoFifths_of_threeFifthsWidth m w hw z hz hScale)
  have hs : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

end NHBandPoisson
