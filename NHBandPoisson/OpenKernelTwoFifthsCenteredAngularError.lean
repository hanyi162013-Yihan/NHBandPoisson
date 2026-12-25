module

public import NHBandPoisson.OpenKernelTwoFifthsComparisonLimit

/-! The angular clipping error is exponentially small in width and
therefore tolerates a scalar correction to either density. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_centered_weighted
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (c : ℕ → ℝ) (hc₀ : ∀ n, 0 ≤ c n)
    (hc : ∀ᶠ n in atTop, c n ≤ Real.exp
      ((openPathCoercivityConstant (2 / 5) / 16) * ((w n + 2 : ℕ) : ℝ)))
    {K : ℝ} (hK : 0 ≤ K) (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ᶠ n in atTop, ∀ x, ψ n x ≤ K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|)) :
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) (2 / 5) (2 / 5) ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x)) ∧
      Tendsto (fun n ↦ c n * ((∫ x, |f n x - d n x| * ψ n x) / Z n) / p n) atTop (𝓝 0) := by
  intro f d Z p
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hM (n : ℕ) : 1 ≤ M n := by
    unfold M
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hp (n : ℕ) : 0 < p n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hGap : ∀ᶠ n in atTop, 76516 ≤ (C / 4) * Real.sqrt (W n / 2) := by
    have hHalf : Tendsto (fun n ↦ W n / 2) atTop atTop :=
      (hWidth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun _ ↦ by ring)
    exact ((Real.tendsto_sqrt_atTop.comp hHalf).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop _
  obtain ⟨B, _hB, hBound⟩ := exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_integral_le
  have hDom : ∀ᶠ n in atTop, B * M n - C / 4 * W n + C / 16 * W n ≤ -(C / 8 * W n) := by
    have hSmall := hRatio.const_mul B
    rw [mul_zero] at hSmall
    filter_upwards [hSmall.eventually (Iio_mem_nhds (by positivity : 0 < C / 16))] with n hn
    change B * (M n / W n) < C / 16 at hn
    rw [← mul_div_assoc] at hn
    linarith only [(div_lt_iff₀ (hWp n)).mp hn]
  have hTerms : ∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x) ∧
      (∫ x, |f n x - d n x| * ψ n x) / Z n ≤ (2 * K) * Real.exp (B * M n - C / 4 * W n) := by
    filter_upwards [hw.eventually_ge_atTop 100, hGap, hψBound] with n hkn hGn hBd
    have h := hBound (w n) (m n) hkn (hz n) hGn hK (ψ n) (hψ n) (hψ₀ n) hBd
    unfold d openKernelWideClippedLogPrefactor
    simp only [ite_eq_left hkn]
    exact h
  have hNonneg (n : ℕ) : 0 ≤ (∫ x, |f n x - d n x| * ψ n x) / Z n :=
    div_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hψ₀ n x)) (hZ n).le
  refine ⟨hTerms.mono fun _ h ↦ h.1, ?_⟩
  have hFar : Tendsto (fun n ↦ (2 * K) * (W n * Real.exp (-(C / 8 * W n)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (C / 8) (by positivity)).comp hWidth
    simpa only [Real.rpow_one, neg_mul, Function.comp_def, mul_zero] using h.const_mul (2 * K)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (hc₀ n) (hNonneg n)) (hp n).le) ?_ hFar
  filter_upwards [hTerms, hDom, hc] with n hn hd hc'
  have hBd : c n * ((∫ x, |f n x - d n x| * ψ n x) / Z n) ≤ (2 * K) * Real.exp (-(C / 8 * W n)) := by
    refine (mul_le_mul hc' hn.2 (hNonneg n) (Real.exp_pos _).le).trans ?_
    calc
      _ = (2 * K) * Real.exp (B * M n - C / 4 * W n + C / 16 * W n) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by positivity)
  calc
    _ ≤ ((2 * K) * Real.exp (-(C / 8 * W n))) / p n :=
      div_le_div_of_nonneg_right hBd (hp n).le
    _ = ((2 * K) * (W n * Real.exp (-(C / 8 * W n)))) / M n := by
      unfold p
      field_simp [(zero_lt_one.trans_le (hM n)).ne', (hWp n).ne']
      rfl
    _ ≤ _ := div_le_self (by positivity) (hM n)

end NHBandPoisson
