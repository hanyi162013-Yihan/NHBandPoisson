module

public import NHBandPoisson.OpenKernelNearTwoFifthsWidenedShellBound
public import NHBandPoisson.OpenKernelNearTwoFifthsOuterBound

/-! The wider varying-radius shell comparison beats the normalization
of the centered log-density error at the tenth-root cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_cutoff
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (T : ℕ → ℝ) (hT₁ : ∀ n, 1 ≤ T n) (hTL : Tendsto T atTop atTop)
    (hRL : Tendsto (fun n ↦ T n / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (Real.sqrt ((w n + 2 : ℕ) : ℝ) * T n)) atTop (𝓝 0))
    (hFast : ∀ b > (0 : ℝ), Tendsto (fun n ↦ ((w n + 2 : ℕ) : ℝ) * Real.exp (-(b * T n ^ 2))) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - 2 / 5) / 9) / 16 *
        T n ^ 2)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity (w n) (z n) x *
      Real.exp (t * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, c n * f n x) / Z n / p n) atTop (𝓝 0) := by
  intro W Z p f
  let q : ℝ := 2 / 5
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let R (n : ℕ) := T n / s n
  let δ (n : ℕ) := |‖z n‖ ^ 2 - q|
  have hf₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ f n x :=
    mul_nonneg (scaledOpenKernelHomogeneousDensity_pos (w n) (z n) x).le (Real.exp_pos _).le
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let e (n : ℕ) := Real.exp (-(a / 8 * T n ^ 2))
  let e' (n : ℕ) := Real.exp (-(a / 16 * T n ^ 2))
  have ha : 0 < a := by norm_num [a, q]
  have hC : 0 < C := openPathCoercivityConstant_pos (by norm_num [q])
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hM (n : ℕ) : 1 ≤ M n := by unfold M; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (m n)]
  have hp (n : ℕ) : 0 < p n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hR (n : ℕ) : 0 < R n := div_pos (hT n) (hs n)
  have hTR (n : ℕ) : s n * R n = T n := by unfold R; field_simp [(hs n).ne']
  have hWR (n : ℕ) : W n * R n = s n * T n := by
    unfold R
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne']
  have hWR₂ (n : ℕ) : W n * R n ^ 2 = T n ^ 2 := by
    unfold R
    rw [div_pow, Real.sq_sqrt (hWp n).le]
    field_simp [(hWp n).ne']
  have hTLp (j : ℕ) (hj : j ≠ 0) : Tendsto (fun n ↦ T n ^ j) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT₁ n) hj) hTL
  have hTw : Tendsto (fun n ↦ T n ^ 2 / W n) atTop (𝓝 0) := by
    refine (show Tendsto (fun n ↦ R n ^ 2) atTop (𝓝 0) by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hRL.pow 2).congr fun n ↦ ?_
    unfold R
    rw [div_pow, Real.sq_sqrt (hWp n).le]
  have hMW : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := by
    have h := hScale.mul hRL
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (M n / (s n * T n)) * (T n / s n) = M n / W n
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne', (hT n).ne']
  have hδ (n : ℕ) : 0 ≤ δ n := abs_nonneg _
  have hδB : ∀ᶠ n in atTop, δ n ≤ B / s n :=
    hRadius.mono fun n hn ↦ (le_div_iff₀ (hs n)).mpr ((mul_comm _ _).le.trans hn)
  have hδL : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hδ) hδB ?_
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hSL).const_mul B
  have hδR : ∀ᶠ n in atTop, δ n ≤ R n := by
    filter_upwards [hδB, hTL.eventually_ge_atTop B] with n h hn
    exact h.trans (div_le_div_of_nonneg_right hn (hs n).le)
  have hNear : ∀ᶠ n in atTop, ‖z n‖ ^ 2 ≤ 21 / 50 ∧ δ n ≤ 1 / 16 := by
    filter_upwards [hδL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50))] with n hn
    change δ n < 1 / 50 at hn
    have h := le_abs_self (‖z n‖ ^ 2 - q)
    change _ ≤ δ n at h
    constructor
    · unfold q at h
      linarith only [h, hn]
    · linarith only [hn]
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight (by norm_num [q]) (by norm_num [q]) (m n)) (fun _ ↦ Real.exp_pos _)
  obtain ⟨K, hK, ρ, hρ, hρ₁, hShell⟩ :=
    exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_between_cubes_le_widened t ht
  obtain ⟨J, hJ, hOuter⟩ := exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_outerIntegral_le
  have hPad : ∀ᶠ n in atTop, 2 * K * M n ≤ a * W n * R n / 16 := by
    have h := hScale.const_mul (2 * K)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hn
    change 2 * K * (M n / (s n * T n)) < a / 16 at hn
    exact ((div_le_iff₀ (mul_pos (hs n) (hT n))).mp (by simpa only [mul_div_assoc] using hn.le)).trans_eq (by
      rw [← hWR]; ring)
  have hPerturb : ∀ᶠ n in atTop, 765000 * δ n / (W n * R n ^ 2) + 2 * B / (s n * R n) ≤ a / 16 := by
    have h := (((hδL.const_mul (765000 : ℝ)).mul (tendsto_inv_atTop_zero.comp (hTLp 2 (by norm_num)))).add
      ((tendsto_inv_atTop_zero.comp hTL).const_mul (2 * B)))
    simp only [mul_zero, add_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hn
    rw [hWR₂, hTR]
    simpa only [div_eq_mul_inv] using
      (show 765000 * δ n * (T n ^ 2)⁻¹ + 2 * B * (T n)⁻¹ < a / 16 from hn).le
  let F (n : ℕ) := J * M n - (C / 16) * W n * ρ ^ 2 + 3 * W n * δ n + 8 * B ^ 2 / C
  let b := C / 32 * ρ ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hFar : ∀ᶠ n in atTop, a / 16 * T n ^ 2 + F n ≤ -(b * W n) := by
    have h := ((((hMW.const_mul J).add (hδL.const_mul (3 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul (8 * B ^ 2 / C))).add (hTw.const_mul (a / 16)))
    simp only [mul_zero, add_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds hb)] with n hn
    change J * (M n / W n) + 3 * δ n + (8 * B ^ 2 / C) * (W n)⁻¹ +
      (a / 16) * (T n ^ 2 / W n) < b at hn
    have hh := mul_le_mul_of_nonneg_right hn.le (hWp n).le
    have hEq : (J * (M n / W n) + 3 * δ n + (8 * B ^ 2 / C) * (W n)⁻¹ +
          (a / 16) * (T n ^ 2 / W n)) * W n =
        J * M n + 3 * W n * δ n + 8 * B ^ 2 / C + (a / 16) * T n ^ 2 := by field_simp [(hWp n).ne']
    rw [hEq] at hh
    unfold F b at *
    linarith only [hh, show C / 16 * W n * ρ ^ 2 = 2 * (C / 32 * ρ ^ 2 * W n) by ring]
  have hEL : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((hTLp 2 (by norm_num)).const_mul_atTop (by positivity)))
  have hNearL : Tendsto (fun n ↦ (2 * M n * e' n / (1 - e n)) / p n) atTop (𝓝 0) := by
    have h := (hFast (a / 16) (by positivity)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    have hN : Tendsto (fun n ↦ 2 * W n * e' n) atTop (𝓝 0) := by
      simpa only [mul_assoc] using h
    have hD : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hEL
    have h := hN.div hD one_ne_zero
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change (2 * W n * e' n) / (1 - e n) = (2 * M n * e' n / (1 - e n)) / (M n / W n)
    field_simp [(hWp n).ne', (zero_lt_one.trans_le (hM n)).ne']
  have hFarL : Tendsto (fun n ↦ Real.exp (-(b * W n)) / p n) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ W n * Real.exp (-(b * W n))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one, neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp hWidth
    refine squeeze_zero (fun n ↦ div_nonneg (Real.exp_pos _).le (hp n).le) (fun n ↦ ?_) h
    calc
      _ = W n * Real.exp (-(b * W n)) / M n := by
        change Real.exp (-(b * W n)) / (M n / W n) = _
        field_simp [(hWp n).ne']
      _ ≤ _ := div_le_self (by positivity) (hM n)
  have hGap : ∀ᶠ n in atTop, 76516 + t ≤ (C / 4) * Real.sqrt (W n / 8) := by
    have h := (hWidth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (fun n ↦ show (1 / 8) * W n = W n / 8 by ring)
    exact ((Real.tendsto_sqrt_atTop.comp h).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop _
  have hO : ∀ᶠ n in atTop, Integrable (f n) ∧
      (∫ x in (openPathIncrementCube (m n) (s n * ρ))ᶜ, f n x) / Z n ≤ Real.exp (F n) := by
    filter_upwards [hw.eventually_ge_atTop 100, hNear, hRadius, hGap,
      hSL.eventually_ge_atTop (16 * B / C)] with n hwn hq hRad hGapn hBig
    exact hOuter (n := m n) hwn (z n) hq.2 hB hRad hBig hρ.le hρ₁ ht hGapn
  refine ⟨hO.mono fun _ hn ↦ hn.1, ?_⟩
  have h := hNearL.add hFarL
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (hc n) (hf₀ n x)) (hZ n).le) (hp n).le) ?_ h
  filter_upwards [hw.eventually_ge_atTop 100, hNear, hRL.eventually (Iio_mem_nhds hρ), hPad, hRadius, hδR, hPerturb,
    hO, hGauge, hFar]
    with n hwn hq hRρ hPad' hRad' hδRn hPert hOn hcn hF
  let V := openPathIncrementCube (m n) (s n * ρ)
  have hV : MeasurableSet V := measurableSet_openPathIncrementCube _ _
  have hUR : U n = openPathIncrementCube (m n) (s n * R n) := by unfold U; rw [hTR]
  have hSub : U n ⊆ V := fun x hx ↦ mem_openPathIncrementCube.mpr fun i ↦
    (mem_openPathIncrementCube.mp (hUR ▸ hx) i).trans (mul_le_mul_of_nonneg_left hRρ.le (hs n).le)
  have hf := hOn.1
  have hN := hShell (n := m n) hwn (z n) hq.1 (hR n) hRρ.le (by rw [hTR]; exact hT₁ n)
    hPad' hB hRad' hδRn hPert hf
  have hN' : (∫ x in (U n)ᶜ ∩ V, f n x) / Z n ≤ 2 * M n * e n / (1 - e n) := by
    apply (div_le_iff₀ (hZ n)).mpr
    rw [hUR, inter_comm]
    change (∫ x in V ∩ (openPathIncrementCube (m n) (s n * R n))ᶜ, f n x) ≤ _
    have he : Real.exp (-(a * W n * R n ^ 2 / 8)) = e n := by
      rw [mul_assoc a, hWR₂]
      unfold e
      congr 1
      ring
    change (∫ x in V ∩ (openPathIncrementCube (m n) (s n * R n))ᶜ, f n x) ≤
      (2 * M n * Real.exp (-(a * W n * R n ^ 2 / 8)) / (1 - Real.exp (-(a * W n * R n ^ 2 / 8)))) * Z n at hN
    rw [he] at hN
    exact hN
  change c n ≤ Real.exp (a / 16 * T n ^ 2) at hcn
  have hN'' : c n * ((∫ x in (U n)ᶜ ∩ V, f n x) / Z n) ≤ 2 * M n * e' n / (1 - e n) := by
    have hpN : 0 ≤ (∫ x in (U n)ᶜ ∩ V, f n x) / Z n :=
      div_nonneg (integral_nonneg (hf₀ n)) (hZ n).le
    have he : Real.exp (a / 16 * T n ^ 2) * e n = e' n := by
      unfold e e'
      rw [← Real.exp_add]
      congr 1
      ring
    refine (mul_le_mul hcn hN' hpN (Real.exp_pos _).le).trans_eq ?_
    calc
      _ = (2 * M n) * (Real.exp (a / 16 * T n ^ 2) * e n) / (1 - e n) := by ring
      _ = _ := by rw [he]
  have hO' : c n * ((∫ x in Vᶜ, f n x) / Z n) ≤ Real.exp (-(b * W n)) := by
    have hpO : 0 ≤ (∫ x in Vᶜ, f n x) / Z n :=
      div_nonneg (integral_nonneg (hf₀ n)) (hZ n).le
    refine (mul_le_mul hcn (show (∫ x in Vᶜ, f n x) / Z n ≤ Real.exp (F n) from hOn.2) hpO
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hF
  change (∫ x in (U n)ᶜ, c n * f n x) / Z n / p n ≤ _
  rw [integral_const_mul, mul_div_assoc, ← integral_add_compl (μ := volume.restrict (U n)ᶜ) hV hf.integrableOn,
    Measure.restrict_restrict hV, Measure.restrict_restrict hV.compl, inter_comm V, inter_comm Vᶜ,
    inter_eq_right.mpr (compl_subset_compl.mpr hSub), add_div, mul_add, add_div]
  exact add_le_add (div_le_div_of_nonneg_right hN'' (hp n).le) (div_le_div_of_nonneg_right hO' (hp n).le)

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - 2 / 5) / 9) / 16 *
        openPathTenthRootCutoff ((w n + 2 : ℕ) : ℝ) ^ 2)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity (w n) (z n) x *
      Real.exp (t * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, c n * f n x) / Z n / p n) atTop (𝓝 0) := by
  intro W T Z p f
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hT₅ (n : ℕ) : T n ^ 5 = Real.sqrt (W n) := openPathTenthRootCutoff_pow_five (hWp n).le
  have hRL : Tendsto (fun n ↦ T n / Real.sqrt (W n)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)).congr fun n ↦ ?_
    change (T n ^ 4)⁻¹ = T n / Real.sqrt (W n)
    rw [← hT₅]
    field_simp [(zero_lt_one.trans_le (hT n)).ne']
  have hScale' : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (Real.sqrt (W n) * T n)) atTop (𝓝 0) := by
    refine hScale.congr fun n ↦ ?_
    change _ / W n ^ (3 / 5 : ℝ) = _ / _
    rw [← openPathTenthRootCutoff_pow_six (hWp n).le, ← hT₅]
    change _ / T n ^ 6 = _ / (T n ^ 5 * T n)
    rw [pow_succ]
  have hFast (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ W n * Real.exp (-(b * T n ^ 2))) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_width_pow_mul_exp_neg_openPathTenthRootCutoff_sq W hW hWidth 1 hb
  exact integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_cutoff
    m w hw z T hT hTL hRL hScale' hFast hB hRadius t ht c hc hGauge

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_tail_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - 2 / 5) / 9) / 16 *
        openPathTenthRootCutoff ((w n + 2 : ℕ) : ℝ) ^ 2)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ,
      c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x) / Z n / p n) atTop (𝓝 0) := by
  intro W T Z p
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    (integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_threeFifthsWidth
      m w hw z hScale hB hRadius 0 le_rfl c hc hGauge).2

end NHBandPoisson
