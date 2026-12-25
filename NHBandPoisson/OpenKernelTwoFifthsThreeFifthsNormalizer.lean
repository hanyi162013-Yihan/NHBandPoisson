module

public import NHBandPoisson.OpenKernelTwoFifthsCenteredMomentTransfer

/-! The normalized and unnormalized centered comparisons use the
same scalar for the actual and the compensated kernel densities. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def openKernelThreeFifthsCenter {n : ℕ} (k : ℕ) (z : ℂ) : ℝ :=
  let W : ℝ := (k + 2 : ℕ)
  Real.exp (-openPathSignedErrorCenter (n := n) (2 / 5) (2 / 5) W
    (openPathTenthRootCutoff W) (openKernelWideClippedLogPrefactor k z))

theorem abs_openKernelWideClippedLogPrefactor_sub_le {n : ℕ} (k : ℕ) (z : ℂ) (x y : Fin (n + 1) → ℝ) :
    |openKernelWideClippedLogPrefactor k z x - openKernelWideClippedLogPrefactor k z y| ≤ 76516 * ∑ i, |x i - y i| := by
  unfold openKernelWideClippedLogPrefactor
  split_ifs with h
  · exact abs_openKernelClippedLogPrefactor_sub_le h z x y
  · simp only [sub_self, abs_zero]
    positivity

theorem tendsto_openKernelThreeFifths_centered_normalizer
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) /
      (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))) atTop (𝓝 0)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
    let C := openPathCoercivityConstant (2 / 5)
    Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≤ Real.exp (C / 16 * W n)) ∧
      Tendsto (fun n ↦ (∫ x, c n * scaledOpenKernelTwoFifthsDensity (n := m n) (w n) (z n) x) /
        (∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x)) atTop (𝓝 1) := by
  intro W c C
  let q : ℝ := 2 / 5
  let a := 2 * (1 - q) / 9
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let Z (n : ℕ) := ∫ x, g n x
  have hC : 0 < C := openPathCoercivityConstant_pos (by norm_num)
  have ha : 0 < a := by norm_num [a, q]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hRatio := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hL (n : ℕ) (x y : Fin (m n + 1) → ℝ) : |H n x - H n y| ≤ 76516 * ∑ i, |x i - y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_le _ _ x y
  obtain ⟨hCmp, hGauge⟩ := tendsto_openPathCompensatedDensity_centered_of_threeFifthsWidth (q := q) (r := q)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num : (0 : ℝ) ≤ 76516)
    m W hW hWidth hScale H hH hL
  have hc : ∀ᶠ n in atTop, c n ≤ Real.exp (C / 16 * W n) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hWidth
    have h' : Tendsto (fun n ↦ a * openPathTenthRootCutoff (W n) ^ 2 / W n) atTop (𝓝 0) := by
      have hh := h.const_mul a
      rw [mul_zero] at hh
      refine hh.congr fun n ↦ ?_
      have hWp := zero_lt_one.trans_le (hW n)
      change a * W n ^ (-(4 / 5 : ℝ)) = a * openPathTenthRootCutoff (W n) ^ 2 / W n
      rw [openPathTenthRootCutoff_pow hWp.le, show (-(4 / 5 : ℝ)) = (2 : ℕ) / (10 : ℝ) - 1 by norm_num,
        Real.rpow_sub hWp, Real.rpow_one]
      ring
    filter_upwards [hGauge, h'.eventually (Iio_mem_nhds hC)] with n hn hb
    refine hn.trans (Real.exp_le_exp.mpr ?_)
    have hWp := zero_lt_one.trans_le (hW n)
    have h := (div_lt_iff₀ hWp).mp hb
    change a / 16 * openPathTenthRootCutoff (W n) ^ 2 ≤ C / 16 * W n
    calc
      _ = (a * openPathTenthRootCutoff (W n) ^ 2) / 16 := by ring
      _ ≤ (C * W n) / 16 := div_le_div_of_nonneg_right h.le (by norm_num)
      _ = _ := by ring
  have hgI (n : ℕ) : Integrable (g n) :=
    integrable_openPathFlatGaussianWeight (by norm_num [q]) (by norm_num [q]) (m n)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n)) (hgI n) (fun _ ↦ Real.exp_pos _)
  have hdI : ∀ᶠ n in atTop, Integrable (fun x ↦ c n * d n x) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop 76516]
      with n hn
    exact (integrable_scaledOpenPathCompensatedDensity (by norm_num [q]) (by norm_num [q]) (by norm_num [q])
      (by norm_num [q]) (hW n) hn (hH n) (by intro y; simpa only [Pi.zero_apply, sub_zero] using hL n y 0)).const_mul _
  have hMass : Tendsto (fun n ↦ (∫ x, c n * d n x) / Z n) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hCmp
    filter_upwards [hdI] with n hd
    rw [Real.dist_eq, ← div_self (hZ n).ne', ← sub_div, abs_div, abs_of_pos (hZ n)]
    apply div_le_div_of_nonneg_right _ (hZ n).le
    rw [← integral_sub hd (hgI n)]
    exact abs_integral_le_integral_abs
  refine ⟨hRatio, hc, ?_⟩
  have hUnit : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ,
      1 ≤ 1 * Real.exp ((C / 16) * ∑ i, |x i|) := Eventually.of_forall fun n x ↦ by
    rw [one_mul]
    exact Real.one_le_exp (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)))
  have hD : (∀ᶠ n in atTop, Integrable (fun x ↦ (c n * d n x) * 1)) ∧
      Tendsto (fun n ↦ ((∫ x, (c n * d n x) * 1) / Z n) / 1) atTop (𝓝 1) := by
    simpa only [mul_one, div_one] using And.intro hdI hMass
  have h := tendsto_centered_integral_scaledOpenKernelTwoFifthsDensity_of_compensated
    m w hw z hz hRatio c (fun _ ↦ 1) (fun _ ↦ Real.exp_pos _) (fun _ ↦ zero_lt_one) hc
    (by simpa only [div_one] using hRatio) zero_le_one (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one) hUnit hD
  simpa only [mul_one, div_one] using h

end NHBandPoisson
