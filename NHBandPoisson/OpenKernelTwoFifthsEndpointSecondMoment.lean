module

public import NHBandPoisson.OpenKernelTwoFifthsBrownian
public import NHBandPoisson.OpenPathCompensatedEndpointSquareGlobalLimit

/-! The endpoint second moment of the actual open kernel converges at
the same normalization as its Gaussian endpoint law. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem openPathScaledEndpointSquare_le_exp_abs_sum {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x : Fin (n + 1) → ℝ) :
    openPathScaledEndpointSquare x ≤ (2 / a ^ 2) * Real.exp (a * ∑ i, |x i|) := by
  let S := ∑ i, |x i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSum : |∑ i, x i| ≤ S := Finset.abs_sum_le_sum_abs _ _
  have hM : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hSq : (∑ i, x i) ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs (∑ i, x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hSum 2
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hS)
  unfold openPathScaledEndpointSquare
  calc
    _ ≤ (∑ i, x i) ^ 2 := div_le_self (sq_nonneg _) hM
    _ ≤ S ^ 2 := hSq
    _ ≤ _ := by
      have h := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (show S ^ 2 * a ^ 2 ≤ 2 * Real.exp (a * S) by
        have hAS : 0 ≤ a * S := mul_nonneg ha.le hS
        rw [← mul_pow, mul_comm S a]
        linarith only [he, hAS])
      exact h.trans_eq (by ring)

theorem tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_compensated_moment
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hRatio : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hD :
      let q : ℝ := 2 / 5
      let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) q q ((w n + 2 : ℕ) : ℝ)
        (openKernelWideClippedLogPrefactor (w n) (z n))
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
      (∀ᶠ n in atTop, Integrable (fun x ↦ d n x * openPathScaledEndpointSquare x)) ∧
        Tendsto (fun n ↦ (∫ x, d n x * openPathScaledEndpointSquare x) / Z n)
          atTop (𝓝 (3 / (2 * (1 - q)))))
    (hNorm : Tendsto (fun n ↦ (∫ x, scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n) x) /
      (∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ x, openPathScaledEndpointSquare x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 (5 / 2)) := by
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let Z (n : ℕ) := ∫ x, g n x
  let Φ (n : ℕ) := openPathScaledEndpointSquare (n := m n)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hFm (n : ℕ) : Measurable (f n) := measurable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hFI (n : ℕ) : Integrable (f n) := integrable_scaledOpenKernelTwoFifthsDensity _ (hz n)
  have hΦ (n : ℕ) : Measurable (Φ n) := by unfold Φ openPathScaledEndpointSquare; fun_prop
  have hWt := tendsto_scaledOpenKernelTwoFifthsDensity_sub_clipped_weighted m w hw z hz hRatio
    (K := 2 / (C / 16) ^ 2) (by positivity) Φ hΦ (fun _ ↦ openPathScaledEndpointSquare_nonneg)
    (fun _ ↦ openPathScaledEndpointSquare_le_exp_abs_sum (by positivity : 0 < C / 16))
  have hInt : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x * Φ n x) := by
    filter_upwards [hWt.1, hD.1] with n hA hB
    refine (hA.add hB).mono' ((hFm n).mul (hΦ n)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    change ‖f n x * Φ n x‖ ≤ |f n x - d n x| * Φ n x + d n x * Φ n x
    have hP := openPathScaledEndpointSquare_nonneg x
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ f n x from (scaledOpenKernelTwoFifthsDensity_pos _ _ x).le) hP)]
    have h := mul_le_mul_of_nonneg_right (le_abs_self (f n x - d n x)) hP
    rw [sub_mul] at h
    exact (sub_le_iff_le_add).mp h
  have hDiff : Tendsto (fun n ↦ (∫ x, f n x * Φ n x) / Z n - (∫ x, d n x * Φ n x) / Z n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ hWt.2
    filter_upwards [hD.1, hInt] with n hd hf
    rw [← sub_div, abs_div, abs_of_pos (hZ n)]
    have hSub : ((∫ x, f n x * Φ n x) - (∫ x, d n x * Φ n x)) =
        ∫ x, (f n x - d n x) * Φ n x := by
      simp_rw [sub_mul]
      exact (integral_sub hf hd).symm
    rw [hSub]
    apply div_le_div_of_nonneg_right _ (hZ n).le
    have hAbs := abs_integral_le_integral_abs (f := fun x ↦ (f n x - d n x) * Φ n x) (μ := volume)
    have he (x : Fin (m n + 1) → ℝ) : |(f n x - d n x) * Φ n x| = |f n x - d n x| * Φ n x := by
      rw [abs_mul, abs_of_nonneg (openPathScaledEndpointSquare_nonneg x)]
    simpa only [he] using hAbs
  have hAll : Tendsto (fun n ↦ (∫ x, f n x * Φ n x) / Z n) atTop (𝓝 (5 / 2)) := by
    have h := hDiff.add hD.2
    rw [show 3 / (2 * (1 - q)) = 5 / 2 by norm_num [q], zero_add] at h
    exact h.congr fun n ↦ by
      change _ - (∫ x, d n x * Φ n x) / Z n + (∫ x, d n x * Φ n x) / Z n = _
      rw [sub_add_cancel]
  have h := hAll.div hNorm one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  unfold scaledOpenPinnedKernelIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_twoFifths (hz n)]
  have hP (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelTwoFifthsDensity_pos _ _ x
  change ((∫ x, f n x * Φ n x) / Z n) / ((∫ x, f n x) / Z n) =
    ∫ x, Φ n x ∂(normalizedPositiveDensityLaw volume (f n) (hFm n) (hFI n) hP : Measure (Fin (m n + 1) → ℝ))
  rw [integral_normalizedPositiveDensityLaw_eq_div volume (hFm n) (hFI n) hP (Φ n)]
  have hZf : 0 < ∫ x, f n x := integral_pos_of_measurable_pos volume (hFm n) (hFI n) hP
  field_simp [(hZ n).ne', hZf.ne']

theorem tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, openPathScaledEndpointSquare x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 (5 / 2)) := by
  let q : ℝ := 2 / 5
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hW (n : ℕ) : 1 ≤ W n := by
    unfold W
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  have hRatio : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) :=
    (openPathGaussianShellCutoff_limits hq hq₁ m W hW hWidth hScale).2.2.2.2.2
  have hD := tendsto_integral_openPathCompensatedDensity_mul_endpointSquare
    hq hq₂ hq hq₂.le (by norm_num : (0 : ℝ) ≤ 76516) m hm W hW hWidth hScale H hH hLip
  have hNorm := (tendsto_openKernelTwoFifths_normalizers m w hw z hz hScale).2.1
  exact tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_compensated_moment
    m w hw z hz hRatio hD hNorm

end NHBandPoisson
