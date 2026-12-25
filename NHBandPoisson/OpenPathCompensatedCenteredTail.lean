module

public import NHBandPoisson.OpenPathCenteredWidthCutoff

/-! Centering the signed log error extends the open Gaussian comparison to
chain lengths (o(W^{3/5})). -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_openPathCompensatedDensity_centered_tail_of_threeFifthsWidth
    {q r L : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / (W n) ^ (3 / 5 : ℝ)) atTop (𝓝 0))
    (H : (n : ℕ) → (Fin (k n + 1) → ℝ) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip₀ : ∀ n y, |H n y - H n 0| ≤ L * ∑ i, |y i|)
    (d : ℕ → ℝ) (hd₀ : ∀ n, 0 ≤ d n)
    (hGauge : ∀ᶠ n in atTop,
      d n ≤ Real.exp ((2 * (1 - q) / 9) / 16 * openPathTenthRootCutoff (W n) ^ 2)) :
    let f (n : ℕ) := scaledOpenPathCompensatedDensity q r (W n) (H n)
    let Z (n : ℕ) := ∫ x : Fin (k n + 1) → ℝ, openPathFlatGaussianWeight q x
    let U (n : ℕ) := openPathIncrementCube (k n) (openPathTenthRootCutoff (W n))
    let p (n : ℕ) := ((k n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in (U n)ᶜ, d n * f n x) / Z n / p n) atTop (𝓝 0) := by
  intro f Z U p
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let s (n : ℕ) := Real.sqrt (W n)
  let u (n : ℕ) := T n ^ 2
  let R (n : ℕ) := T n / s n
  let e (n : ℕ) := Real.exp (-(a / 8 * u n))
  let e' (n : ℕ) := Real.exp (-(a / 16 * u n))
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  have hq₂ : q < 2 / 3 := by linarith only [hq']
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq₁]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hR (n : ℕ) : 0 < R n := div_pos (hT n) (hs n)
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hT₁₀ (n : ℕ) : T n ^ 10 = W n := openPathTenthRootCutoff_pow_ten (hWp n).le
  have hTR (n : ℕ) : s n * R n = T n := by unfold R; field_simp [(hs n).ne']
  have hWR (n : ℕ) : W n * R n = T n ^ 6 := by
    unfold R
    rw [← hT₅, ← hT₁₀]
    field_simp [(hT n).ne']
  have hWR₂ (n : ℕ) : W n * (R n) ^ 2 = u n := by
    unfold R u
    rw [div_pow, Real.sq_sqrt (hWp n).le]
    field_simp [(hWp n).ne']
  have hu (n : ℕ) : 1 ≤ u n := one_le_pow₀ (hT₁ n)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hUL : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (2 : ℕ) ≠ 0)) hTL
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hRL : Tendsto R atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)).congr ?_
    intro n
    change (T n ^ 4)⁻¹ = T n / s n
    rw [← hT₅]
    field_simp [(hT n).ne']
  have hScale' : Tendsto (fun n ↦ M n / T n ^ 6) atTop (𝓝 0) := by
    refine hScale.congr fun n ↦ ?_
    change M n / W n ^ (3 / 5 : ℝ) = M n / T n ^ 6
    rw [openPathTenthRootCutoff_pow_six (hWp n).le]
  have hMW := tendsto_length_div_width_of_threeFifthsWidth k W hW hScale
  have huW : Tendsto (fun n ↦ u n / W n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (8 : ℕ) ≠ 0)) hTL)).congr ?_
    intro n
    change (T n ^ 8)⁻¹ = T n ^ 2 / W n
    rw [← hT₁₀]
    field_simp [(hT n).ne']
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (k n))
      (integrable_openPathFlatGaussianWeight hq₀ hq₁ (k n)) (fun _ ↦ Real.exp_pos _)
  obtain ⟨P, hP, E, hE, ρ, hρ, hρ₁, hShell⟩ :=
    exists_scaledOpenPathCompensated_densityIntegrals_le_shells hq₀ hq₂ hr hr' hL
  have hGap : ∀ᶠ n in atTop, L ≤ (C / 4) * s n :=
    (hSL.const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop L
  have hPad : ∀ᶠ n in atTop, 2 * P * M n ≤ a * W n * R n / 8 := by
    have h := hScale'.const_mul (2 * P)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 8))] with n hn
    change (2 * P) * (M n / T n ^ 6) < a / 8 at hn
    rw [← mul_div_assoc] at hn
    rw [mul_assoc a, hWR]
    linarith only [(div_lt_iff₀ (pow_pos (hT n) _)).mp hn]
  let b := C / 4 * ρ ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hFarDom : ∀ᶠ n in atTop, a / 16 * u n + E * M n - (C / 2) * W n * ρ ^ 2 ≤ -(b * W n) := by
    have h := (huW.const_mul (a / 16)).add (hMW.const_mul E)
    simp only [mul_zero, add_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds hb)] with n hn
    change (a / 16) * (u n / W n) + E * (M n / W n) < b at hn
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] at hn
    have hn' := (div_lt_iff₀ (hWp n)).mp hn
    unfold b at hn' ⊢
    linarith only [hn']
  have hEL : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hUL.const_mul_atTop (by positivity : 0 < a / 8)))
  have hM₁ (n : ℕ) : 1 ≤ M n := by
    unfold M
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n))
  have hp (n : ℕ) : 0 < p n := div_pos (zero_lt_one.trans_le (hM₁ n)) (hWp n)
  have hWE : Tendsto (fun n ↦ 2 * W n * e' n) atTop (𝓝 0) := by
    have h := (tendsto_width_pow_mul_exp_neg_openPathTenthRootCutoff_sq W hW hWidth 1
      (by positivity : 0 < a / 16)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by
      change 2 * (W n ^ 1 * e' n) = 2 * W n * e' n
      rw [pow_one, mul_assoc]
  have hNear : Tendsto (fun n ↦ (2 * M n * e' n / (1 - e n)) / p n) atTop (𝓝 0) := by
    have hD := (tendsto_const_nhds (x := (1 : ℝ))).sub hEL
    rw [sub_zero] at hD
    have h := hWE.div hD one_ne_zero
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    have hden : 1 - e n ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (by positivity : 0 < a / 8)
        (zero_lt_one.trans_le (hu n)))))).ne'
    change 2 * W n * e' n / (1 - e n) = (2 * M n * e' n / (1 - e n)) / (M n / W n)
    field_simp [hden, (hWp n).ne', (zero_lt_one.trans_le (hM₁ n)).ne']
  have hFar : Tendsto (fun n ↦ Real.exp (-(b * W n)) / p n) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp hWidth
    have h' : Tendsto (fun n ↦ W n * Real.exp (-(b * W n))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one, neg_mul] using h
    refine squeeze_zero (fun n ↦ div_nonneg (Real.exp_pos _).le (hp n).le) (fun n ↦ ?_) h'
    calc
      _ = W n * Real.exp (-(b * W n)) / M n := by
        change Real.exp (-(b * W n)) / (M n / W n) = _
        field_simp [(hWp n).ne', (zero_lt_one.trans_le (hM₁ n)).ne']
      _ ≤ _ := div_le_self (mul_nonneg (hWp n).le (Real.exp_pos _).le) (hM₁ n)
  have h := hNear.add hFar
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun _ ↦
    mul_nonneg (hd₀ n) (Real.exp_pos _).le) (hZ n).le) (hp n).le) ?_ h
  filter_upwards [hGap, hPad, hRL.eventually (Iio_mem_nhds hρ), hGauge, hFarDom] with n hg hp' hRρ hd hDom
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (hp n).le
  have h := (hShell (hW n) (hR n) hRρ.le (by rw [hTR]; exact hT₁ n) hp' hg (H n) (hH n) (hLip₀ n)).2
  have he : a * W n * R n ^ 2 / 8 = a / 8 * u n := by rw [mul_assoc, hWR₂]; ring
  change (∫ x in (openPathIncrementCube (k n) (s n * R n))ᶜ, f n x) ≤
    (2 * M n * Real.exp (-(a * W n * R n ^ 2 / 8)) / (1 - Real.exp (-(a * W n * R n ^ 2 / 8))) +
      Real.exp (E * M n - (C / 2) * W n * ρ ^ 2)) * Z n at h
  rw [hTR, he] at h
  have h' := (div_le_iff₀ (hZ n)).mpr h
  change (∫ x in (U n)ᶜ, f n x) / Z n ≤ 2 * M n * e n / (1 - e n) + _ at h'
  change d n ≤ Real.exp (a / 16 * u n) at hd
  rw [integral_const_mul, mul_div_assoc]
  refine (mul_le_mul hd h'
    (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (hZ n).le) (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    have hEE : Real.exp (a / 16 * u n) * (2 * M n * e n) = 2 * M n * e' n := by
      unfold e e'
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hEE]
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hDom])

end NHBandPoisson
