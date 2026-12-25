module

public import NHBandPoisson.OpenPathClippedCubicComparison
public import NHBandPoisson.OpenPathCompensatedSqrtLogWidth

/-! The cubic envelope removes the logarithmic loss from the open
Gaussian comparison whenever the exact flat precision admits the
uniform innovation bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def openPathEighthRootCutoff (W : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt W))

theorem tendsto_openPathCompensatedDensity_integrals_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let Z (n : ℕ) := ∫ x, g n x
    let U (n : ℕ) := openPathIncrementCube (k n) (openPathEighthRootCutoff (W n))
    Tendsto (fun n ↦ (∫ x, |f n x - g n x|) / Z n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x) / Z n / (((k n + 1 : ℕ) : ℝ) / W n))
        atTop (𝓝 0) := by
  intro f g Z U
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let D := 2 * Real.exp (1 / (2 * a))
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let u (n : ℕ) := Real.sqrt (s n)
  let T (n : ℕ) := Real.sqrt (u n)
  let R (n : ℕ) := T n / s n
  let e (n : ℕ) := Real.exp (-(a / 8 * u n))
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hq₂ : q < 2 / 3 := by linarith only [hq']
  have hr₁ : r ≤ 1 := by linarith only [hr']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs₁ (n : ℕ) : 1 ≤ s n := by unfold s; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hW n)
  have hu₁ (n : ℕ) : 1 ≤ u n := by unfold u; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hs₁ n)
  have hT₁ (n : ℕ) : 1 ≤ T n := by unfold T; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hu₁ n)
  have hs (n : ℕ) : 0 < s n := zero_lt_one.trans_le (hs₁ n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hR (n : ℕ) : 0 < R n := div_pos (hT n) (hs n)
  have hS₂ (n : ℕ) : (s n) ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hU₂ (n : ℕ) : (u n) ^ 2 = s n := Real.sq_sqrt (hs n).le
  have hT₂ (n : ℕ) : (T n) ^ 2 = u n := Real.sq_sqrt (zero_le_one.trans (hu₁ n))
  have hT₄ (n : ℕ) : (T n) ^ 4 = s n := by
    rw [show (T n) ^ 4 = ((T n) ^ 2) ^ 2 by ring, hT₂, hU₂]
  have hTR (n : ℕ) : s n * R n = T n := by
    unfold R
    field_simp [(hs n).ne']
  have hWR₂ (n : ℕ) : W n * (R n) ^ 2 = u n := by
    unfold R
    rw [div_pow, hS₂, hT₂]
    field_simp [(hWp n).ne']
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hUL : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp hSL
  have hTL : Tendsto T atTop atTop := Real.tendsto_sqrt_atTop.comp hUL
  have hRL : Tendsto R atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (3 : ℕ) ≠ 0)) hTL)).congr ?_
    intro n
    change ((T n) ^ 3)⁻¹ = T n / s n
    rw [← hT₄]
    field_simp [(hT n).ne']
  have hMW : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (hWp n).le) (fun n ↦ ?_) hScale
    have h : s n ≤ W n := by
      rw [← hS₂]
      exact le_self_pow₀ (hs₁ n) (by norm_num : (2 : ℕ) ≠ 0)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hs n) h
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (k n)) (integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n))
    (fun _ ↦ Real.exp_pos _)
  obtain ⟨K, hK, hCenter⟩ := exists_setIntegral_abs_scaledOpenPathCompensatedDensity_sub_gaussian_cube_le_clippedCubics hq hq'
  obtain ⟨A, hA, hCube⟩ := exists_openPathCompensatedEnergy_cubic_error_sumCubes
  obtain ⟨B, hB, E, hE, ρ, hρ, hρ₁, hShell⟩ :=
    exists_scaledOpenPathCompensated_densityIntegrals_le_shells hq₀ hq₂ hr hr' hL
  have hPad : ∀ᶠ n in atTop, 2 * B * M n ≤ a * W n * R n / 8 := by
    have h := hScale.const_mul (2 * B)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 8))] with n hn
    change (2 * B) * (M n / s n) < a / 8 at hn
    rw [← mul_div_assoc] at hn
    have hS := (div_lt_iff₀ (hs n)).mp hn
    have hR' : W n * R n = s n * T n := by rw [← hS₂, pow_two, mul_assoc, hTR]
    have hU' := mul_le_mul_of_nonneg_left (hT₁ n) (by positivity : 0 ≤ a / 8 * s n)
    rw [mul_one] at hU'
    rw [mul_assoc a, hR']
    linarith only [hS, hU']
  have hGap : ∀ᶠ n in atTop, L ≤ (C / 4) * s n :=
    (hSL.const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop L
  let F (n : ℕ) := Real.exp (E * M n - (C / 2) * W n * ρ ^ 2)
  let c := C / 4 * ρ ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hDom : ∀ᶠ n in atTop, E * M n - (C / 2) * W n * ρ ^ 2 ≤ -(c * W n) := by
    have h := hMW.const_mul E
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds hc)] with n hn
    change E * (M n / W n) < c at hn
    rw [← mul_div_assoc] at hn
    have hED := (div_lt_iff₀ (hWp n)).mp hn
    unfold c at hED ⊢
    linarith only [hED]
  have hFar : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (Real.exp_pos _).le) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hWidth.const_mul_atTop hc)))
    filter_upwards [hDom] with n hn
    exact Real.exp_le_exp.mpr hn
  have hEL : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hUL.const_mul_atTop (by positivity : 0 < a / 8)))
  have hNum : Tendsto (fun n ↦ 2 * M n * e n) atTop (𝓝 0) := by
    have hSE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (a / 8) (by positivity)).comp hUL
    have h : Tendsto (fun n ↦ 2 * s n * e n) atTop (𝓝 0) := by
      have h := hSE.const_mul (2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 2 * ((u n) ^ (2 : ℝ) * Real.exp (-(a / 8) * u n)) = _
      rw [Real.rpow_two, hU₂, neg_mul, ← mul_assoc]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h
    filter_upwards [hScale.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    change M n / s n < 1 at hn
    have hn' := (div_lt_iff₀ (hs n)).mp hn
    rw [one_mul] at hn'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'.le (by norm_num)) (Real.exp_pos _).le
  have hGeo : Tendsto (fun n ↦ 2 * M n * e n / (1 - e n)) atTop (𝓝 0) := by
    have hDen := (tendsto_const_nhds (x := (1 : ℝ))).sub hEL
    rw [sub_zero] at hDen
    have h := hNum.div hDen one_ne_zero
    rw [zero_div] at h
    exact h
  let Q := D * (6 * A + L) + ((3 * A + L) * K) ^ 2
  have hIn : Tendsto (fun n ↦ Real.exp (Q * (M n / s n)) - 1) atTop (𝓝 0) := by
    have h := hScale.const_mul Q
    rw [mul_zero] at h
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using ((Real.continuous_exp.tendsto 0).comp h).sub_const 1
  have hCoeff (n : ℕ) :
      (M n / s n) * D * (6 * A + L) + M n * (((3 * A * (T n) ^ 2 + L) / s n) * K) ^ 2 ≤ Q * (M n / s n) := by
    rw [hT₂]
    have hL' : L ≤ L * u n := le_mul_of_one_le_right hL (hu₁ n)
    have hBound : ((3 * A * u n + L) / s n) * K ≤ (((3 * A + L) * u n) / s n) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hL']) (hs n).le) hK.le
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hBound 2) (Nat.cast_nonneg _))).trans_eq ?_
    unfold Q
    rw [mul_pow, div_pow, mul_pow, hU₂]
    field_simp [(hs n).ne']
    ring
  have hShellBound : ∀ᶠ n in atTop, (∫ x in (U n)ᶜ, f n x) / Z n ≤ 2 * M n * e n / (1 - e n) + F n := by
    filter_upwards [hGap, hPad, hRL.eventually (Iio_mem_nhds hρ)] with n hGn hPn hRρ
    have h := (hShell (hW n) (hR n) hRρ.le (by rw [hTR]; exact hT₁ n) hPn hGn (H n) (hH n) (hLip n)).2
    have hEq : a * W n * (R n) ^ 2 / 8 = a / 8 * u n := by
      rw [mul_assoc, hWR₂]
      ring
    change (∫ x in (openPathIncrementCube (k n) (s n * R n))ᶜ, f n x) ≤
      (2 * M n * Real.exp (-(a * W n * (R n) ^ 2 / 8)) / (1 - Real.exp (-(a * W n * (R n) ^ 2 / 8))) +
        F n) * Z n at h
    rw [hTR, hEq] at h
    exact (div_le_iff₀ (hZ n)).mpr h
  refine ⟨?_, ?_⟩
  · have hTot := (((hIn.add hGeo).add hNum).add hFar)
    simp only [add_zero] at hTot
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) ?_ hTot
    filter_upwards [hGap, hShellBound, hRL.eventually (Iio_mem_nhds hρ)] with n hGn hfOut hRρ
    have hLipn := hLip n
    have hG' : L ≤ (C / 2) * s n := hGn.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (hs n).le)
    have hfI := integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hr hr' (hW n) hG' (hH n) hLipn
    have hgI := integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)
    have hUset : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
    have hLoc : (∫ x in U n, |f n x - g n x|) / Z n ≤ Real.exp (Q * (M n / s n)) - 1 := by
      have hE' := hCenter (k n) (hWp n) hL hA.le (hT n).le hfI hLipn
        (hCube q r (R n) ⟨hq₀, hq₁.le⟩ ⟨hr, hr₁⟩ (hR n).le (hRρ.le.trans hρ₁))
      exact ((div_le_iff₀ (hZ n)).mpr hE').trans (sub_le_sub_right (Real.exp_le_exp.mpr (hCoeff n)) _)
    have hgOut : (∫ x in (U n)ᶜ, g n x) / Z n ≤ 2 * M n * e n := by
      have h := setIntegral_openPathWidenedGaussianWeight_cube_compl_le hq₀ hq₁ (b := 0) le_rfl
        (by norm_num) (hT n).le (k n)
      simp only [openPathWidenedGaussianWeight, sub_zero, Real.sqrt_one, one_smul, zero_mul, zero_sub, hT₂] at h
      apply (div_le_iff₀ (hZ n)).mpr
      refine h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity : 0 ≤ 2 * M n)) (hZ n).le)
      change -(a * u n / 4) ≤ -(a / 8 * u n)
      linarith only [mul_nonneg ha.le (zero_le_one.trans (hu₁ n))]
    have hOut : (∫ x in (U n)ᶜ, |f n x - g n x|) / Z n ≤
        2 * M n * e n / (1 - e n) + F n + 2 * M n * e n := by
      have h : (∫ x in (U n)ᶜ, |f n x - g n x|) ≤ (∫ x in (U n)ᶜ, f n x) + ∫ x in (U n)ᶜ, g n x := by
        rw [← integral_add hfI.integrableOn hgI.integrableOn]
        exact integral_mono (hfI.sub hgI).abs.integrableOn (hfI.add hgI).integrableOn fun x ↦
          (abs_sub _ _).trans_eq (by rw [abs_of_pos (show 0 < f n x from Real.exp_pos _),
            abs_of_pos (show 0 < g n x from Real.exp_pos _)])
      exact (div_le_div_of_nonneg_right h (hZ n).le).trans (by rw [add_div]; exact add_le_add hfOut hgOut)
    have hAbs : Integrable (fun x ↦ |f n x - g n x|) := (hfI.sub hgI).abs
    rw [← integral_add_compl hUset hAbs, add_div]
    exact (add_le_add hLoc hOut).trans_eq (by ring)
  · let p (n : ℕ) := M n / W n
    have hM (n : ℕ) : 1 ≤ M n := by
      unfold M
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n))
    have hp (n : ℕ) : 0 < p n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
    have hWE : Tendsto (fun n ↦ 2 * W n * e n) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (a / 8)
        (by positivity)).comp hUL).const_mul (2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 2 * (u n ^ (4 : ℝ) * Real.exp (-(a / 8) * u n)) = 2 * W n * e n
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show u n ^ 4 = (u n ^ 2) ^ 2 by ring, hU₂, hS₂, ← mul_assoc, neg_mul]
    have hNear : Tendsto (fun n ↦ (2 * M n * e n / (1 - e n)) / p n) atTop (𝓝 0) := by
      have hDen := (tendsto_const_nhds (x := (1 : ℝ))).sub hEL
      rw [sub_zero] at hDen
      have h := hWE.div hDen one_ne_zero
      rw [zero_div] at h
      refine h.congr fun n ↦ ?_
      change 2 * W n * e n / (1 - e n) = 2 * M n * e n / (1 - e n) / (M n / W n)
      rw [show 2 * M n * e n / (1 - e n) / (M n / W n) =
        2 * W n * e n / (1 - e n) by
          have hden : 1 - e n ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (div_pos ha (by norm_num)) (zero_lt_one.trans_le (hu₁ n)))))).ne'
          field_simp [hden, (zero_lt_one.trans_le (hM n)).ne', (hWp n).ne']]
    have hFarRel : Tendsto (fun n ↦ F n / p n) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hWidth
      have h' : Tendsto (fun n ↦ W n * Real.exp (-(c * W n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.rpow_one, neg_mul] using h
      refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Real.exp_pos _).le (hp n).le) ?_ h'
      filter_upwards [hDom] with n hn
      calc
        _ ≤ Real.exp (-(c * W n)) / p n := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hn) (hp n).le
        _ = (W n * Real.exp (-(c * W n))) / M n := by
          unfold p
          field_simp [(hWp n).ne', (zero_lt_one.trans_le (hM n)).ne']
        _ ≤ _ := div_le_self (mul_nonneg (hWp n).le (Real.exp_pos _).le) (hM n)
    have h := hNear.add hFarRel
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (hZ n).le) (hp n).le) ?_ h
    filter_upwards [hShellBound] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right hn (hp n).le

theorem tendsto_openPathCompensatedDensity_integral_abs_sub_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let g (n : ℕ) := openPathFlatGaussianWeight (n := k n) q
    let Z (n : ℕ) := ∫ x, g n x
    Tendsto (fun n ↦ (∫ x, |f n x - g n x|) / Z n) atTop (𝓝 0) :=
  (tendsto_openPathCompensatedDensity_integrals_of_sqrtWidth hq hq' hr hr' hL k W hW hWidth
    hScale H hH hLip).1

theorem tendsto_tvDist_openPathCompensatedGibbs_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (hGap : ∀ n, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W n))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let hI (n : ℕ) := integrable_openPathCompensatedGibbsDensity (q := q)
      (by linarith only [hq]) (by linarith only [hq']) hr hr' (hW n) (hGap n) (hH n) (hLip n)
    Tendsto (fun n ↦ tvDist
      ((openPathCompensatedGibbsProbabilityLaw q r (W n) (H n) (hH n) (hI n)).map
        (fun x i ↦ Real.sqrt (W n) * x i) : Measure (Fin (k n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  intro hI
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hq₂ : q < 2 / 3 := by linarith only [hq']
  have h := (tendsto_openPathCompensatedDensity_integral_abs_sub_of_sqrtWidth
    hq hq' hr hr' hL k W hW hWidth hScale H hH hLip).const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  have hS := integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hr hr' (hW n) (hGap n) (hH n) (hLip n)
  have hg := integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)
  rw [openPathCompensatedGibbsProbabilityLaw_map_scale q r (W n) (zero_lt_one.trans_le (hW n))
    (H n) (hH n) (hI n) hS, openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (k n) hg]
  exact (tvDist_normalizedPositiveDensityLaw_le volume
    (measurable_scaledOpenPathCompensatedDensity q r (W n) (hH n))
    (measurable_openPathFlatGaussianWeight q (k n)) hS hg
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)).trans_eq (by ring)

open PlanarPoissonSample

theorem tendsto_openPathCompensatedGibbsPathLaw_of_sqrtWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / Real.sqrt (W n)) atTop (𝓝 0))
    (hGap : ∀ n, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W n))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|) :
    let hI (n : ℕ) := integrable_openPathCompensatedGibbsDensity (q := q)
      (by linarith only [hq]) (by linarith only [hq']) hr hr' (hW n) (hGap n) (hH n) (hLip n)
    Tendsto (fun n ↦ openPathCompensatedGibbsPathLaw q r (W n) (H n) (hH n) (hI n))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  intro hI
  let P (n : ℕ) := (openPathCompensatedGibbsProbabilityLaw q r (W n) (H n) (hH n) (hI n)).map
    (fun x i ↦ Real.sqrt (W n) * x i)
  have hTV := tendsto_tvDist_openPathCompensatedGibbs_of_sqrtWidth hq hq' hr hr' hL k W hW hWidth hScale
    hGap H hH hLip
  exact (tendsto_openPathInterpolatedLaw_of_tvDist (by linarith only [hq]) (by linarith only [hq']) k hk P hTV).congr
    (fun n ↦ (openPathCompensatedGibbsPathLaw_eq_map_scaled q r (W n) (zero_le_one.trans (hW n))
      (H n) (hH n) (hI n)).symm)

end NHBandPoisson
