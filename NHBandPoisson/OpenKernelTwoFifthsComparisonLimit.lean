module

public import NHBandPoisson.OpenKernelTwoFifthsScaledComparison

/-! The actual angular mixture and clipped density have the same
asymptotic integrals for weights with a fixed exponential envelope. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def openKernelWideClippedLogPrefactor {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) : ℝ :=
  if 100 ≤ k then openKernelClippedLogPrefactor k z y else 0

theorem measurable_openKernelWideClippedLogPrefactor {n : ℕ} (k : ℕ) (z : ℂ) :
    Measurable (openKernelWideClippedLogPrefactor (n := n) k z) := by
  unfold openKernelWideClippedLogPrefactor
  split_ifs with h
  · exact (continuous_openKernelClippedLogPrefactor h z).measurable
  · exact measurable_const

theorem abs_openKernelWideClippedLogPrefactor_sub_zero_le {n : ℕ} (k : ℕ) (z : ℂ) (y : Fin (n + 1) → ℝ) :
    |openKernelWideClippedLogPrefactor k z y - openKernelWideClippedLogPrefactor (n := n) k z 0| ≤
      76516 * ∑ i, |y i| := by
  unfold openKernelWideClippedLogPrefactor
  split_ifs with h
  · simpa only [Pi.zero_apply, sub_zero] using abs_openKernelClippedLogPrefactor_sub_le h z y 0
  · simp only [sub_self, abs_zero]
    positivity

theorem tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_and_relative
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ n x, ψ n x ≤ K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|)) :
    let q : ℝ := 2 / 5
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |f n x - d n x| * ψ n x) / Z n) atTop (𝓝 0)
      ∧ Tendsto (fun n ↦ (∫ x, |f n x - d n x| * ψ n x) / Z n /
          (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
  intro q f d Z
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let C := openPathCoercivityConstant q
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hGap : ∀ᶠ n in atTop, 76516 ≤ (C / 4) * Real.sqrt (W n / 2) := by
    have hHalf : Tendsto (fun n ↦ W n / 2) atTop atTop :=
      (hWidth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun _ ↦ by ring)
    exact ((Real.tendsto_sqrt_atTop.comp hHalf).const_mul_atTop (by positivity : 0 < C / 4)).eventually_ge_atTop _
  obtain ⟨B, _hB, hBound⟩ := exists_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_integral_le
  have hDom : ∀ᶠ n in atTop, B * M n - C / 4 * W n ≤ -(C / 8 * W n) := by
    have hSmall := hRatio.const_mul B
    rw [mul_zero] at hSmall
    filter_upwards [hSmall.eventually (Iio_mem_nhds (by positivity : 0 < C / 8))] with n hn
    change B * (M n / W n) < C / 8 at hn
    rw [← mul_div_assoc] at hn
    have h := (div_lt_iff₀ (hWp n)).mp hn
    linarith only [h]
  have hFar : Tendsto (fun n ↦ (2 * K) * Real.exp (B * M n - C / 4 * W n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hWidth.const_mul_atTop (by positivity : 0 < C / 8)))).const_mul (2 * K)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h
    filter_upwards [hDom] with n hn
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) (by positivity)
  have hTerms : ∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x) ∧
      (∫ x, |f n x - d n x| * ψ n x) / Z n ≤ (2 * K) * Real.exp (B * M n - C / 4 * W n) := by
    filter_upwards [hw.eventually_ge_atTop 100, hGap] with n hkn hGn
    have h := hBound (w n) (m n) hkn (hz n) hGn hK (ψ n) (hψ n) (hψ₀ n) (hψBound n)
    have hHn : openKernelWideClippedLogPrefactor (n := m n) (w n) (z n) =
        openKernelClippedLogPrefactor (w n) (z n) := by
      funext y
      simp [openKernelWideClippedLogPrefactor, hkn]
    unfold d
    rw [hHn]
    exact h
  have hNonneg (n : ℕ) : 0 ≤ (∫ x, |f n x - d n x| * ψ n x) / Z n :=
    div_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hψ₀ n x)) (hZ n).le
  refine ⟨hTerms.mono fun n hn ↦ hn.1,
    squeeze_zero' (Eventually.of_forall hNonneg) (hTerms.mono fun n hn ↦ hn.2) hFar, ?_⟩
  have hM (n : ℕ) : 1 ≤ M n := by
    unfold M
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hp (n : ℕ) : 0 < M n / W n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
  have hFarRel : Tendsto (fun n ↦ (2 * K) * (W n * Real.exp (-(C / 8 * W n)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (C / 8) (by positivity)).comp hWidth
    simpa only [Real.rpow_one, neg_mul, Function.comp_def, mul_zero] using h.const_mul (2 * K)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hNonneg n) (hp n).le) ?_ hFarRel
  filter_upwards [hTerms, hDom] with n hn hd
  have hRel : (2 * K) * Real.exp (B * M n - C / 4 * W n) ≤ (2 * K) * Real.exp (-(C / 8 * W n)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by positivity)
  calc
    _ ≤ ((2 * K) * Real.exp (-(C / 8 * W n))) / (M n / W n) :=
      div_le_div_of_nonneg_right (hn.2.trans hRel) (hp n).le
    _ = ((2 * K) * (W n * Real.exp (-(C / 8 * W n)))) / M n := by
      field_simp [(zero_lt_one.trans_le (hM n)).ne', (hWp n).ne']
    _ ≤ _ := div_le_self (by positivity) (hM n)

theorem tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) (ψ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hψ : ∀ n, Measurable (ψ n)) (hψ₀ : ∀ n x, 0 ≤ ψ n x)
    (hψBound : ∀ n x, ψ n x ≤ K * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|)) :
    let q : ℝ := 2 / 5
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |f n x - d n x| * ψ n x) / Z n) atTop (𝓝 0) := by
  exact ⟨(tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_and_relative
    m w hw z hz hRatio hK ψ hψ hψ₀ hψBound).1,
    (tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_and_relative
      m w hw z hz hRatio hK ψ hψ hψ₀ hψBound).2.1⟩

theorem tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    let q : ℝ := 2 / 5
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
    Tendsto (fun n ↦ (∫ x, |f n x - d n x|) / Z n) atTop (𝓝 0) := by
  have hC : 0 < openPathCoercivityConstant (2 / 5) := openPathCoercivityConstant_pos (by norm_num)
  have hBound (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      1 ≤ 1 * Real.exp ((openPathCoercivityConstant (2 / 5) / 16) * ∑ i, |x i|) := by
    rw [one_mul]
    exact Real.one_le_exp (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))
  have h := (tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted m w hw z hz hRatio
    (K := 1) zero_le_one (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one) hBound).2
  simpa only [mul_one] using h

theorem tendsto_openKernelTwoFifths_normalizers_of_density_comparison
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hClipped :
      let q : ℝ := 2 / 5
      let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
        (openKernelWideClippedLogPrefactor (w n) (z n))
      let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
      Tendsto (fun n ↦ (∫ x, |d n x - g n x|) / ∫ x, g n x) atTop (𝓝 0)) :
    let q : ℝ := 2 / 5
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (d n)) ∧
      Tendsto (fun n ↦ (∫ x, f n x) / Z n) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (∫ x, d n x) / Z n) atTop (𝓝 1) := by
  intro q f d Z
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let C := openPathCoercivityConstant q
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  have hGI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq hq₁ (m n)
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (m n)) (hGI n) (fun _ ↦ Real.exp_pos _)
  have hDI : ∀ᶠ n in atTop, Integrable (d n) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop 76516]
      with n hL
    exact integrable_scaledOpenPathCompensatedDensity hq hq₂ hq hq₂.le (hW n) hL (hH n) (hLip n)
  have hBare : Tendsto (fun n ↦ (∫ x, |f n x - d n x|) / Z n) atTop (𝓝 0) :=
    tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped m w hw z hz hRatio
  have hAbs (n : ℕ) (u v : (Fin (m n + 1) → ℝ) → ℝ) (hu : Integrable u) (hv : Integrable v) :
      |(∫ x, u x) - (∫ x, v x)| ≤ ∫ x, |u x - v x| := by
    rw [← integral_sub hu hv]
    exact abs_integral_le_integral_abs
  have hDist (n : ℕ) (u : (Fin (m n + 1) → ℝ) → ℝ) :
      dist ((∫ x, u x) / Z n) 1 = |(∫ x, u x) - ∫ x, g n x| / Z n := by
    rw [Real.dist_eq, ← div_self (hZ n).ne', ← sub_div, abs_div, abs_of_pos (hZ n)]
  refine ⟨hDI, ?_, ?_⟩
  · have h := hBare.add hClipped
    rw [add_zero] at h
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h
    filter_upwards [hDI] with n hd
    have hf : Integrable (f n) := integrable_scaledOpenKernelTwoFifthsDensity _ (hz n)
    rw [hDist, ← add_div]
    exact div_le_div_of_nonneg_right ((abs_sub_le _ (∫ x, d n x) _).trans
      (add_le_add (hAbs _ _ _ hf hd) (hAbs _ _ _ hd (hGI n)))) (hZ n).le
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hClipped
    filter_upwards [hDI] with n hd
    rw [hDist]
    exact div_le_div_of_nonneg_right (hAbs _ _ _ hd (hGI n)) (hZ n).le

theorem tendsto_openKernelTwoFifths_normalizers
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) :
    let q : ℝ := 2 / 5
    let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
    (∀ᶠ n in atTop, Integrable (d n)) ∧
      Tendsto (fun n ↦ (∫ x, f n x) / Z n) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (∫ x, d n x) / Z n) atTop (𝓝 1) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let q : ℝ := 2 / 5
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  have hRatio := (openPathGaussianShellCutoff_limits (q := q) (by norm_num [q])
    (by norm_num [q]) m W hW hWidth hScale).2.2.2.2.2
  exact tendsto_openKernelTwoFifths_normalizers_of_density_comparison m w hw z hz hRatio
    (tendsto_openPathCompensatedDensity_integrals_of_sqrtLogWidth (q := q) (r := q)
      (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q])
      (by norm_num : (0 : ℝ) ≤ 76516) m W hW hWidth hScale H hH hLip).1

end NHBandPoisson
