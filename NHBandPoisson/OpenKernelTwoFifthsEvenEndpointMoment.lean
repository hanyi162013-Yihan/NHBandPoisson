module

public import NHBandPoisson.OpenKernelTwoFifthsBrownian
public import NHBandPoisson.OpenPathCompensatedEndpointCoshLimit

/-! The actual even exponential endpoint moment has a second-order
expansion at the variance scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem cosh_sub_one_le_exp_of_abs_le {u v : ℝ} (h : |u| ≤ v) :
    Real.cosh u - 1 ≤ Real.exp v := by
  rw [Real.cosh_eq]
  have h₁ := Real.exp_le_exp.mpr ((le_abs_self u).trans h)
  have h₂ := Real.exp_le_exp.mpr ((neg_le_abs u).trans h)
  linarith only [h₁, h₂]

theorem tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_compensated_moment
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hMp : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) (t : ℝ)
    (hD :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) (2 / 5) (2 / 5) (W n)
        (openKernelWideClippedLogPrefactor (w n) (z n))
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      (∀ᶠ n in atTop, Integrable (fun x ↦ d n x * ψ n x)) ∧
        Tendsto (fun n ↦ (∫ x, d n x * ψ n x) / Z n / (((m n + 1 : ℕ) : ℝ) / W n))
          atTop (𝓝 (5 * t ^ 2 / 4)))
    (hNorm : Tendsto (fun n ↦ (∫ x, scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n) x) /
      (∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x)) atTop (𝓝 1)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (∫ x, Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  intro W
  let q : ℝ := 2 / 5
  let a := openPathCoercivityConstant q / 16
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let p (n : ℕ) := M n / W n
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.cosh (t * S n x) - 1
  let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := min (ψ n x) (Real.exp (a * ∑ i, |x i|))
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have ha : 0 < a := by unfold a; positivity [openPathCoercivityConstant_pos hq₂]
  have hW (n : ℕ) : 1 ≤ W n := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hFI (n : ℕ) : Integrable (f n) := integrable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hfM (n : ℕ) : Measurable (f n) := measurable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hfP (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelTwoFifthsDensity_pos _ _ x
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q (m n)) (integrable_openPathFlatGaussianWeight hq hq₁ (m n))
    (fun _ ↦ Real.exp_pos _)
  have hψ (n : ℕ) : Measurable (ψ n) := by unfold ψ S scaledOpenPathEndpoint; fun_prop
  have hψ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ ψ n x := sub_nonneg.mpr (Real.one_le_cosh _)
  have hχ (n : ℕ) : Measurable (χ n) := (hψ n).min (by fun_prop)
  have hEq : ∀ᶠ n in atTop, χ n = ψ n := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop ha).eventually_ge_atTop |t|] with n hn
    funext x
    unfold χ
    apply min_eq_left
    apply cosh_sub_one_le_exp_of_abs_le
    have hs := Real.sqrt_pos.mpr (hWp n)
    have ht : |t| * (Real.sqrt (W n))⁻¹ ≤ a := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hs).mpr hn
    unfold S scaledOpenPathEndpoint
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc]
    exact mul_le_mul ht (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) ha.le
  have hWtd := tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted_and_relative m w hw z hz hMp
    (K := 1) zero_le_one χ hχ
    (fun n x ↦ le_min (hψ₀ n x) (Real.exp_pos _).le) (fun n x ↦ by rw [one_mul]; exact min_le_right _ _)
  have hWt : (∀ᶠ n in atTop, Integrable (fun x ↦ |f n x - d n x| * ψ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |f n x - d n x| * ψ n x) / Z n / p n) atTop (𝓝 0) := by
    refine ⟨?_, hWtd.2.2.congr' ?_⟩
    · filter_upwards [hWtd.1, hEq] with n hn he
      exact he ▸ hn
    · filter_upwards [hEq] with n he
      change (∫ x, |f n x - d n x| * χ n x) / Z n / p n =
        (∫ x, |f n x - d n x| * ψ n x) / Z n / p n
      rw [he]
  have hInt : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x * ψ n x) := by
    filter_upwards [hWt.1, hD.1] with n hA hB
    refine (hA.add hB).mono' ((hfM n).mul (hψ n)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    change ‖f n x * ψ n x‖ ≤ |f n x - d n x| * ψ n x + d n x * ψ n x
    rw [Real.norm_of_nonneg (mul_nonneg (hfP n x).le (hψ₀ n x))]
    have h := mul_le_mul_of_nonneg_right (le_abs_self (f n x - d n x)) (hψ₀ n x)
    rw [sub_mul] at h
    exact (sub_le_iff_le_add).mp h
  have hErr : Tendsto (fun n ↦ (∫ x, f n x * ψ n x) / Z n / p n - (∫ x, d n x * ψ n x) / Z n / p n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hWt.2
    filter_upwards [hInt, hD.1] with n hF hD'
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (hZ n), abs_of_pos (hp n)]
    have he : (∫ x, f n x * ψ n x) - (∫ x, d n x * ψ n x) = ∫ x, (f n x - d n x) * ψ n x := by
      simp_rw [sub_mul]
      exact (integral_sub hF hD').symm
    rw [he]
    apply div_le_div_of_nonneg_right _ (hp n).le
    apply div_le_div_of_nonneg_right _ (hZ n).le
    have hA := abs_integral_le_integral_abs (f := fun x ↦ (f n x - d n x) * ψ n x) (μ := volume)
    have hE (x : Fin (m n + 1) → ℝ) : |(f n x - d n x) * ψ n x| = |f n x - d n x| * ψ n x := by
      rw [abs_mul, abs_of_nonneg (hψ₀ n x)]
    simpa only [hE] using hA
  have hAll : Tendsto (fun n ↦ (∫ x, f n x * ψ n x) / Z n / p n) atTop (𝓝 (5 * t ^ 2 / 4)) := by
    have hDRaw : Tendsto (fun n ↦ (∫ x, d n x * ψ n x) / Z n / p n) atTop (𝓝 (5 * t ^ 2 / 4)) := hD.2
    simpa only [zero_add, sub_add_cancel] using hErr.add hDRaw
  have h := hAll.div hNorm one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  unfold scaledOpenPinnedKernelIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n)]
  change (((∫ x, f n x * ψ n x) / Z n) / p n) / ((∫ x, f n x) / Z n) =
    (∫ x, ψ n x ∂(normalizedPositiveDensityLaw volume (f n) (hfM n) (hFI n) (hfP n) :
      Measure (Fin (m n + 1) → ℝ))) / p n
  rw [integral_normalizedPositiveDensityLaw_eq_div volume (hfM n) (hFI n) (hfP n) (ψ n)]
  have hP : 0 < ∫ x, f n x := integral_pos_of_measurable_pos volume (hfM n) (hFI n) (hfP n)
  field_simp [(hZ n).ne', hP.ne', (hp n).ne']

theorem tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (∫ x, Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  intro W
  let q : ℝ := 2 / 5
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let p (n : ℕ) := M n / W n
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.cosh (t * S n x) - 1
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hW (n : ℕ) : 1 ≤ W n := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hMp : Tendsto p atTop (𝓝 0) :=
    (openPathGaussianShellCutoff_limits hq hq₁ m W hW hWidth hScale).2.2.2.2.2
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hNorm := tendsto_openKernelTwoFifths_normalizers m w hw z hz hScale
  have hD := tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one_of_logTilt
    hq hq₂ hq hq₂.le (by norm_num : (0 : ℝ) ≤ 76516) m hm W hW hWidth hScale H
    (fun n ↦ measurable_openKernelWideClippedLogPrefactor (w n) (z n))
    (fun n y ↦ abs_openKernelWideClippedLogPrefactor_sub_zero_le (w n) (z n) y) t
  have hDRaw : Tendsto (fun n ↦ (∫ x, d n x * ψ n x) / Z n / p n) atTop (𝓝 (5 * t ^ 2 / 4)) := by
    have h := hD.2.mul hNorm.2.2
    rw [mul_one, show (t ^ 2 / 2) * (3 / (2 * (1 - q))) = 5 * t ^ 2 / 4 by norm_num [q]; ring] at h
    refine h.congr' ?_
    filter_upwards [hNorm.1] with n hn
    have hPos : 0 < ∫ x, d n x := integral_pos_of_measurable_pos volume
      (measurable_scaledOpenPathCompensatedDensity q q (W n) (measurable_openKernelWideClippedLogPrefactor _ _))
      hn (fun _ ↦ Real.exp_pos _)
    change (∫ x, d n x * ψ n x) / (∫ x, d n x) / p n * ((∫ x, d n x) / Z n) =
      (∫ x, d n x * ψ n x) / Z n / p n
    field_simp [(hZ n).ne', hPos.ne', (hp n).ne']
  exact tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_compensated_moment
    m w hw z hz hMp t ⟨hD.1, hDRaw⟩ hNorm.2.1

end NHBandPoisson
