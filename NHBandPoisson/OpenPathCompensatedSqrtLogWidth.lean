module

public import NHBandPoisson.OpenPathCompensatedShellComparison
public import NHBandPoisson.OpenPathCompensatedBrownianLimit

/-! The open path limit at the width scale controlled by the local
Gaussian shell comparison. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

def openPathGaussianShellCutoff (q W : ℝ) : ℝ :=
  Real.sqrt ((16 / (2 * (1 - q) / 9)) * (Real.log W / W))

theorem openPathGaussianShellCutoff_limits
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ → ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0)) :
    let R (n : ℕ) := openPathGaussianShellCutoff q (W n)
    let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
    (∀ n, 0 ≤ R n) ∧
      (∀ n, W n * (R n) ^ 2 = (16 / (2 * (1 - q) / 9)) * Real.log (W n)) ∧
      (∀ᶠ n in atTop, 1 ≤ Real.sqrt (W n) * R n) ∧
      Tendsto R atTop (𝓝 0) ∧ Tendsto (fun n ↦ M n * R n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
  intro R M
  let a := 2 * (1 - q) / 9
  let D := 16 / a
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hD : 0 < D := by unfold D; positivity
  have hD₁ : 1 ≤ D := by
    unfold D
    apply (le_div_iff₀ ha).mpr
    unfold a
    linarith only [hq]
  have hRn (n : ℕ) : 0 ≤ R n := Real.sqrt_nonneg _
  have hRsq (n : ℕ) : W n * (R n) ^ 2 = D * Real.log (W n) := by
    unfold R openPathGaussianShellCutoff
    rw [Real.sq_sqrt (by positivity [Real.log_nonneg (hW n), hWp n])]
    change W n * (D * (Real.log (W n) / W n)) = D * Real.log (W n)
    field_simp [(hWp n).ne']
  have hRad : ∀ᶠ n in atTop, 1 ≤ Real.sqrt (W n) * R n := by
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    have hLog : 1 ≤ Real.log (W n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hn
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hRn n))
    rw [one_pow, mul_pow, Real.sq_sqrt (hWp n).le, hRsq]
    exact one_le_mul_of_one_le_of_one_le hD₁ hLog
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    have h' : Tendsto (fun n ↦ D * (Real.log (W n) / W n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one, mul_zero] using h.const_mul D
    simpa only [Function.comp_def, Real.sqrt_zero, R, openPathGaussianShellCutoff, D, a] using
      (Real.continuous_sqrt.tendsto 0).comp h'
  have hMR : Tendsto (fun n ↦ M n * R n) atTop (𝓝 0) := by
    have h := hScale.const_mul (Real.sqrt D)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    unfold R M openPathGaussianShellCutoff
    rw [Real.sqrt_mul hD.le]
    ring
  have hMdiv : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hWp n).le) ?_ hMR
    filter_upwards [hRad] with n hn
    have hs : Real.sqrt (W n) ≤ W n := by
      have h := Real.sqrt_le_sqrt (le_self_pow₀ (hW n) (by norm_num : (2 : ℕ) ≠ 0))
      rwa [Real.sqrt_sq (hWp n).le] at h
    have h₁ : 1 ≤ W n * R n := hn.trans (mul_le_mul_of_nonneg_right hs (hRn n))
    have h₂ : 1 / W n ≤ R n := (div_le_iff₀ (hWp n)).mpr (by rwa [mul_comm])
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
  exact ⟨hRn, hRsq, hRad, hRlim, hMR, hMdiv⟩

theorem tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let Z (n : ℕ) := ∫ x, g n x
    let U (n : ℕ) := openPathIncrementCube (k n) (Real.sqrt (W n) * openPathGaussianShellCutoff q (W n))
    Tendsto (fun n ↦ (∫ x, |f n x - g n x|) / Z n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x) / Z n / (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
  intro f g Z U
  obtain ⟨K, hK, B, hB, ρ, hρ, hρ₁, hRaw⟩ := exists_scaledOpenPathCompensated_densityIntegrals_le_shells hq hq' hr hr' hL
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let R (n : ℕ) := openPathGaussianShellCutoff q (W n)
  let e (n : ℕ) := Real.exp (-(a * W n * (R n) ^ 2 / 8))
  let F (n : ℕ) := (C / 2) * W n * ρ ^ 2 - B * M n
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have ha : 0 < a := by unfold a; positivity [show 0 < 1 - q by linarith only [hq']]
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  obtain ⟨hRn, hRsq, hRad, hRlim, hMR, hMdiv⟩ :=
    openPathGaussianShellCutoff_limits hq (by linarith only [hq']) k W hW hWidth hScale
  have hPad : ∀ᶠ n in atTop, 2 * K * M n ≤ a * W n * R n / 8 := by
    have h := hMR.const_mul (2 * K)
    rw [mul_zero] at h
    filter_upwards [hRad, h.eventually (Iio_mem_nhds (by positivity : 0 < a / 8))] with n hRadn hn
    have hR₀ : 0 < R n := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (W n)) h
      linarith only [hh, hRadn]
    have h₁ := pow_le_pow_left₀ zero_le_one hRadn 2
    rw [one_pow, mul_pow, Real.sq_sqrt (hWp n).le] at h₁
    apply le_of_mul_le_mul_right _ hR₀
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a / 8)
    change (2 * K) * (M n * R n) < a / 8 at hn
    linarith only [hn, h₂]
  have hGap' : ∀ᶠ n in atTop, L ≤ C / 4 * Real.sqrt (W n) :=
    ((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop L
  have hE (n : ℕ) : e n = ((W n) ^ 2)⁻¹ := by
    have he : a * W n * (R n) ^ 2 / 8 = 2 * Real.log (W n) := by
      rw [mul_assoc, hRsq]
      change a * (16 / a * Real.log (W n)) / 8 = 2 * Real.log (W n)
      field_simp [ha.ne']
      ring
    unfold e
    rw [he, Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (hWp n)]
  have hElim : Tendsto e atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hW n) (by norm_num : (2 : ℕ) ≠ 0)) hWidth)).congr (fun n ↦ (hE n).symm)
  have hNum : Tendsto (fun n ↦ 2 * M n * e n) atTop (𝓝 0) := by
    have hb := hMdiv.const_mul (2 : ℝ)
    rw [mul_zero] at hb
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hb
    rw [hE]
    have he : ((W n) ^ 2)⁻¹ ≤ (W n)⁻¹ :=
      (inv_le_inv₀ (pow_pos (hWp n) 2) (hWp n)).mpr (le_self_pow₀ (hW n) (by norm_num))
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * M n)).trans_eq (by ring)
  have hGeo : Tendsto (fun n ↦ 2 * M n * e n / (1 - e n)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hElim
    change Tendsto ((fun n ↦ 2 * M n * e n) / (fun n ↦ 1 - e n)) atTop (𝓝 0)
    simpa only [zero_div] using hNum.div h₁ one_ne_zero
  have hFarLower : ∀ᶠ n in atTop, (C / 4 * ρ ^ 2) * W n ≤ F n := by
    have h := hMdiv.const_mul B
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < C / 4 * ρ ^ 2))] with n hn
    change B * (M n / W n) < C / 4 * ρ ^ 2 at hn
    rw [← mul_div_assoc] at hn
    have h₁ := (div_lt_iff₀ (hWp n)).mp hn
    unfold F
    linarith only [h₁]
  have hFlim : Tendsto F atTop atTop :=
    tendsto_atTop_mono' _ hFarLower (hWidth.const_mul_atTop (by positivity : 0 < C / 4 * ρ ^ 2))
  have hTail : Tendsto (fun n ↦ Real.exp (-(F n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hFlim)
  have hIn : Tendsto (fun n ↦ Real.exp (K * M n * R n) - 1) atTop (𝓝 0) := by
    have h := (hMR.const_mul K).congr (fun n ↦ (mul_assoc K (M n) (R n)).symm)
    rw [mul_zero] at h
    simpa only [Function.comp_apply, Real.exp_zero, sub_self] using
      ((Real.continuous_exp.tendsto 0).comp h).sub_const 1
  have hTotal : Tendsto (fun n ↦ (Real.exp (K * M n * R n) - 1) +
      2 * M n * e n / (1 - e n) + 2 * M n * e n + Real.exp (-(F n))) atTop (𝓝 0) := by
    simpa only [add_zero] using (((hIn.add hGeo).add hNum).add hTail)
  let p (n : ℕ) := M n / W n
  have hMp (n : ℕ) : 0 < M n := by unfold M; positivity
  have hM₁ (n : ℕ) : 1 ≤ M n := by
    unfold M
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n))
  have hp (n : ℕ) : 0 < p n := div_pos (hMp n) (hWp n)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq (by linarith only [hq']) (k n))
      (fun _ ↦ Real.exp_pos _)
  have hTerms : ∀ᶠ n in atTop,
      (∫ x, |f n x - g n x|) / Z n ≤
        (Real.exp (K * M n * R n) - 1) + 2 * M n * e n / (1 - e n) + 2 * M n * e n + Real.exp (-(F n)) ∧
      (∫ x in (U n)ᶜ, f n x) / Z n ≤ 2 * M n * e n / (1 - e n) + Real.exp (-(F n)) := by
    filter_upwards [hRad, hRlim.eventually (Iio_mem_nhds hρ), hPad, hGap'] with n hRadn hRρ hPadn hGn
    have hR₀ : 0 < R n := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (W n)) h
      linarith only [hh, hRadn]
    have h := hRaw (hW n) hR₀ hRρ.le hRadn hPadn hGn (H n) (hH n) (hLip n)
    refine ⟨(div_le_iff₀ (hZ n)).mpr ?_, (div_le_iff₀ (hZ n)).mpr ?_⟩
    · simpa only [F, neg_sub, M, e, a, C] using h.1
    · simpa only [F, neg_sub, M, e, a, C] using h.2
  refine ⟨squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) (hTerms.mono fun _ hn ↦ hn.1) hTotal, ?_⟩
  have hGeoRel : Tendsto (fun n ↦ (2 * M n * e n / (1 - e n)) / p n) atTop (𝓝 0) := by
    have hN : Tendsto (fun n ↦ 2 / W n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hWidth).const_mul (2 : ℝ)
    have hD₀ : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hElim
    have h : Tendsto (fun n ↦ (2 / W n) / (1 - e n)) atTop (𝓝 0) := by
      change Tendsto ((fun n ↦ 2 / W n) / (fun n ↦ 1 - e n)) atTop (𝓝 0)
      simpa only [zero_div] using hN.div hD₀ one_ne_zero
    refine h.congr fun n ↦ ?_
    rw [div_right_comm (2 * M n * e n), hE]
    congr 1
    unfold p
    field_simp [(hWp n).ne', (hMp n).ne']
  have hTailRel : Tendsto (fun n ↦ Real.exp (-(F n)) / p n) atTop (𝓝 0) := by
    let c := C / 4 * ρ ^ 2
    have hc : 0 < c := by unfold c; positivity
    have hBound : Tendsto (fun n ↦ W n * Real.exp (-(c * W n))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hWidth
      simpa only [Function.comp_def, Real.rpow_one, neg_mul] using h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Real.exp_pos _).le (hp n).le) ?_ hBound
    filter_upwards [hFarLower] with n hn
    have he := Real.exp_le_exp.mpr (neg_le_neg hn)
    calc
      _ ≤ Real.exp (-(c * W n)) / p n := div_le_div_of_nonneg_right he (hp n).le
      _ = Real.exp (-(c * W n)) * W n / M n := by unfold p; field_simp [(hMp n).ne', (hWp n).ne']
      _ ≤ _ := (div_le_self (mul_nonneg (Real.exp_pos _).le (hWp n).le) (hM₁ n)).trans_eq (mul_comm _ _)
  have hRhs : Tendsto (fun n ↦ (2 * M n * e n / (1 - e n) + Real.exp (-(F n))) / p n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hGeoRel.add hTailRel
  exact squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (hZ n).le) (hp n).le)
    (hTerms.mono fun n hn ↦ div_le_div_of_nonneg_right hn.2 (hp n).le) hRhs

theorem tendsto_tvDist_openPathCompensatedGibbs_of_sqrtLogWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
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
  have hq₁ : q < 1 := by linarith only [hq']
  have h := (tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth
    hq hq' hr hr' hL k W hW hWidth hScale H hH hLip).1.const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  have hS := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW n) (hGap n) (hH n) (hLip n)
  have hg := integrable_openPathFlatGaussianWeight hq hq₁ (k n)
  rw [openPathCompensatedGibbsProbabilityLaw_map_scale q r (W n) (zero_lt_one.trans_le (hW n))
    (H n) (hH n) (hI n) hS, openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq₁ (k n) hg]
  exact (tvDist_normalizedPositiveDensityLaw_le volume
    (measurable_scaledOpenPathCompensatedDensity q r (W n) (hH n))
    (measurable_openPathFlatGaussianWeight q (k n)) hS hg
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)).trans_eq (by ring)

/-- The nonlinear compensated cumulative path has the exact Brownian
variance coefficient when length times the square root of log-width
divided by width tends to zero. -/
theorem tendsto_openPathCompensatedGibbsPathLaw_of_sqrtLogWidth
    {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0))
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
  have hTV := tendsto_tvDist_openPathCompensatedGibbs_of_sqrtLogWidth hq hq' hr hr' hL k W hW hWidth hScale
    hGap H hH hLip
  exact (tendsto_openPathInterpolatedLaw_of_tvDist hq (by linarith only [hq']) k hk P hTV).congr fun n ↦
    (openPathCompensatedGibbsPathLaw_eq_map_scaled q r (W n) (zero_le_one.trans (hW n))
      (H n) (hH n) (hI n)).symm

end NHBandPoisson
