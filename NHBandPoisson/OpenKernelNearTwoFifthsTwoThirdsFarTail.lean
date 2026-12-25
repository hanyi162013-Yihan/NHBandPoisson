module

public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsMediumTail
public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsTail

/-! The centered far-tail estimate starts at the sixth-root cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_far_tail_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTwelfthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity (w n) (z n) x *
      Real.exp (t * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n ^ 2))ᶜ,
        openKernelTwoThirdsCenter (m n) (w n) (z n) * f n x) /
          Z n / p n) atTop (𝓝 0) := by
  intro W T Z p f
  let q : ℝ := 2 / 5
  let a := 2 * (1 - q) / 9
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let V (n : ℕ) := T n ^ 2
  let c (n : ℕ) := openKernelTwoThirdsCenter (m n) (w n) (z n)
  let L := 2 * Real.exp (1 / (2 * a))
  have ha : 0 < a := by norm_num [a, q]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hs₁ (n : ℕ) : 1 ≤ s n := Real.one_le_sqrt.mpr (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathTwelfthRootCutoff (hW n)
  have hTp (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT n)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTwelfthRootCutoff hWidth
  have hTV (n : ℕ) : T n ≤ V n := le_self_pow₀ (hT n) (by norm_num)
  have hV (n : ℕ) : 1 ≤ V n := (hT n).trans (hTV n)
  have hVL : Tendsto V atTop atTop := tendsto_atTop_mono hTV hTL
  have hT₆ (n : ℕ) : T n ^ 6 = s n := openPathTwelfthRootCutoff_pow_six (hWp n).le
  have hT₁₂ (n : ℕ) : T n ^ 12 = W n := openPathTwelfthRootCutoff_pow_twelve (hWp n).le
  have hTs (n : ℕ) : T n ≤ s n := by rw [← hT₆]; exact le_self_pow₀ (hT n) (by norm_num)
  have hMp : Tendsto (fun n ↦ M n / T n ^ 8) atTop (𝓝 0) := hScale.congr fun n ↦ by
    rw [show T n ^ 8 = W n ^ (2 / 3 : ℝ) from openPathTwelfthRootCutoff_pow_eight (hWp n).le]
  have hPad : Tendsto (fun n ↦ M n / (s n * V n)) atTop (𝓝 0) := hMp.congr fun n ↦ by
    unfold V
    rw [← hT₆, ← pow_add]
  have hInv₄ : Tendsto (fun n ↦ (T n ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)
  have hR : Tendsto (fun n ↦ V n / s n) atTop (𝓝 0) := hInv₄.congr fun n ↦ by
    unfold V
    rw [← hT₆]
    field_simp [(hTp n).ne']
  have hFast (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ W n * Real.exp (-(b * V n ^ 2))) atTop (𝓝 0) := by
    have h := tendsto_width_pow_mul_exp_neg_cutoff_sq_of_pow (W := W) hV hVL 3
      (fun n ↦ by unfold V; rw [← pow_mul, ← pow_mul]; exact hT₁₂ n) 1 hb
    simpa only [pow_one] using h
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  obtain ⟨K, hK, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  have hGauge : ∀ᶠ n in atTop, c n ≤ Real.exp (a / 16 * V n ^ 2) := by
    have hL := ((hInv₄.const_mul (765000 * B)).add (hMp.const_mul (K * L)))
    simp only [mul_zero, add_zero] at hL
    filter_upwards [hRadius, hNear, hw.eventually_ge_atTop 100,
      hL.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hRad hNear' hwn hn
    have hδ : |‖z n‖ ^ 2 - q| ≤ B :=
      (le_mul_of_one_le_left (abs_nonneg _) (hs₁ n)).trans hRad
    have h := abs_openKernelClippedLogRatioCenter_le (m n) (w n) (z n) (hTp n).le
      (by positivity : 0 ≤ K * T n ^ 2 / s n)
      (hLog (n := m n) hwn (z n) hNear' hRad (hT n) (hTs n)).2
    apply Real.exp_le_exp.mpr
    have h' := (neg_le_abs (openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n))).trans h
    change -openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n) ≤ _
    refine h'.trans ((add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num)) le_rfl).trans ?_)
    change 765000 * B + K * T n ^ 2 / s n * (M n * L) ≤ a / 16 * V n ^ 2
    have he : 765000 * B + K * T n ^ 2 / s n * (M n * L) =
        (765000 * B * (T n ^ 4)⁻¹ + K * L * (M n / T n ^ 8)) * V n ^ 2 := by
      unfold V
      rw [← hT₆]
      field_simp [(hTp n).ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)
  exact integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_cutoff
    m w hw z V hV hVL hR hPad hFast hB hRadius t ht c (fun _ ↦ (Real.exp_pos _).le) hGauge

end NHBandPoisson
