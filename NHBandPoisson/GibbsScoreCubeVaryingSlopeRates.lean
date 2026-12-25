module

public import NHBandPoisson.GibbsScoreCubeLogSquaredWidthRates

/-! Clipping rates when the log tilt's slope can grow with the width. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem width_mul_gibbsIncrementRadius_log_cutoff_sq_le {δ W L : ℝ} (hδ : 0 < δ)
    (hW : Real.exp 1 ≤ W) (hL : 0 ≤ L) (hLW : L / W ≤ 1) :
    W * (gibbsIncrementRadius δ W L (2 * Real.log W)) ^ 2 ≤
      (112 * (1000 / δ) ^ 2) * (L + Real.log W) := by
  let a := 2 * L / W
  let b := Real.sqrt (28 * (2 * Real.log W) / W)
  have hWp : 0 < W := (Real.exp_pos _).trans_le hW
  have hLog : 1 ≤ Real.log W := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hW
  have hA : W * a ^ 2 ≤ 4 * L := by
    have h := mul_le_mul_of_nonneg_left hLW (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
    calc
      _ = (4 * L) * (L / W) := by unfold a; field_simp [hWp.ne']; ring
      _ ≤ _ := h.trans_eq (mul_one _)
  have hB : W * b ^ 2 = 56 * Real.log W := by
    unfold b
    rw [Real.sq_sqrt (by positivity [zero_le_one.trans hLog])]
    field_simp [hWp.ne']
    ring
  have he : gibbsIncrementRadius δ W L (2 * Real.log W) = (1000 / δ) * (a + b) := by
    unfold gibbsIncrementRadius a b
    ring
  have h := mul_le_mul_of_nonneg_left
    (show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by nlinarith only [sq_nonneg (a - b)])
    (show 0 ≤ W * (1000 / δ) ^ 2 by positivity)
  rw [he, mul_pow, ← mul_assoc]
  refine h.trans ?_
  have hD : W * (a ^ 2 + b ^ 2) ≤ 56 * (L + Real.log W) := by
    rw [mul_add, hB]
    linarith only [hA, hL]
  calc
    _ = (2 * (1000 / δ) ^ 2) * (W * (a ^ 2 + b ^ 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring)

theorem scoreCubeClippedRates_of_varyingLogSlope {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n : ℝ) * (L n + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0)) :
    let u (n : ℕ) := 2 * Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
    let a (n : ℕ) := 24 * (W n * C * (2 * r n) ^ 2 + L n) / (δ * Real.sqrt (W n))
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun n ↦ (ℓ n : ℝ) * (a n) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2 * (ℓ n : ℝ) * Real.exp (-(u n))) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, L n < W n / 2) := by
  intro u r a
  let B := 112 * (1000 / δ) ^ 2
  let D := (24 / δ) * (4 * C * B + 1)
  have hWbig := hWidth.eventually_ge_atTop (Real.exp 1)
  have hLog : ∀ᶠ n in atTop, 1 ≤ Real.log (W n) := hWbig.mono fun n hn ↦ by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hn
  have hRate : Tendsto (fun n ↦ L n / W n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hL n) (hW n).le) ?_ hScale
    filter_upwards [hLog] with n hn
    have hA : L n ≤ L n + Real.log (W n) := le_add_of_nonneg_right (zero_le_one.trans hn)
    have hB : 1 ≤ L n + Real.log (W n) := hn.trans (le_add_of_nonneg_left (hL n))
    have hC : L n ≤ (L n + Real.log (W n)) ^ 2 := hA.trans (le_self_pow₀ hB (by norm_num))
    have hℓ₁ : 1 ≤ (ℓ n : ℝ) := by exact_mod_cast hℓ n
    exact div_le_div_of_nonneg_right
      (hC.trans (le_mul_of_one_le_left (sq_nonneg _) hℓ₁)) (hW n).le
  have hGap : ∀ᶠ n in atTop, L n < W n / 2 := by
    refine (hRate.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ ?_
    have h := (div_lt_iff₀ (hW n)).mp hn
    linarith only [h]
  have hLogRate : Tendsto (fun n ↦ Real.log (W n) / W n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    simpa only [Function.comp_def, Real.rpow_one] using h
  have hR₀ : Tendsto r atTop (𝓝 0) := by
    have hA : Tendsto (fun n ↦ 2 * (L n / W n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hRate.const_mul (2 : ℝ)
    have hB : Tendsto (fun n ↦ 56 * (Real.log (W n) / W n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hLogRate.const_mul (56 : ℝ)
    have hS : Tendsto (fun n ↦ Real.sqrt (56 * (Real.log (W n) / W n))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto _).comp hB
    have h : Tendsto (fun n ↦ (1000 / δ) *
        (2 * (L n / W n) + Real.sqrt (56 * (Real.log (W n) / W n)))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hA.add hS).const_mul (1000 / δ)
    refine h.congr fun n ↦ ?_
    unfold r gibbsIncrementRadius u
    rw [show 2 * (L n / W n) = 2 * L n / W n by ring,
      show 56 * (Real.log (W n) / W n) = 28 * (2 * Real.log (W n)) / W n by ring]
    ring
  refine ⟨hR₀, ?_, ?_, hGap⟩
  · have hRate' := hScale.const_mul (D ^ 2)
    rw [mul_zero] at hRate'
    have hr : ∀ᶠ n in atTop, 0 ≤ r n := hLog.mono fun n hn ↦ by
      unfold r gibbsIncrementRadius u
      positivity [hW n, hL n, zero_le_one.trans hn]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hRate'
    filter_upwards [hWbig, hLog, hGap, hr] with n hWn hLogn hGn hrn
    have hLW : L n / W n ≤ 1 := (div_le_one (hW n)).mpr (by linarith only [hGn, hW n])
    have hR := width_mul_gibbsIncrementRadius_log_cutoff_sq_le hδ hWn (hL n) hLW
    change W n * (r n) ^ 2 ≤ B * (L n + Real.log (W n)) at hR
    have hCubic : W n * C * (2 * r n) ^ 2 ≤ 4 * C * B * (L n + Real.log (W n)) := by
      have h := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 4 * C)
      linarith only [h]
    have hLinear : L n ≤ L n + Real.log (W n) := le_add_of_nonneg_right (zero_le_one.trans hLogn)
    have hA : a n ≤ D * (L n + Real.log (W n)) / Real.sqrt (W n) := by
      unfold a D
      calc
        _ ≤ (24 / δ) * (4 * C * B * (L n + Real.log (W n)) + (L n + Real.log (W n))) /
            Real.sqrt (W n) := by
          have h := mul_le_mul_of_nonneg_left (add_le_add hCubic hLinear) (by positivity : 0 ≤ 24 / δ)
          refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq' ?_
          field_simp [hδ.ne', (Real.sqrt_pos.mpr (hW n)).ne']
        _ = _ := by ring
    have hA₀ : 0 ≤ a n := by unfold a; positivity [hW n, hL n]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA 2) (Nat.cast_nonneg (ℓ n))
    refine h.trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (hW n).le]
    ring
  · have hScale' := hScale.const_mul 2
    rw [mul_zero] at hScale'
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hScale'
    filter_upwards [hWbig, hLog] with n hWn hLogn
    have hWp := hW n
    have hW₁ : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans hWn
    have he : Real.exp (-(u n)) = ((W n) ^ 2)⁻¹ := by
      change Real.exp (-(2 * Real.log (W n))) = _
      rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hWp]
    have hInv : ((W n) ^ 2)⁻¹ ≤ (L n + Real.log (W n)) ^ 2 / W n := by
      rw [← one_div]
      refine (div_le_div_of_nonneg_left zero_le_one hWp (le_self_pow₀ hW₁ (by norm_num))).trans ?_
      exact div_le_div_of_nonneg_right (one_le_pow₀ (hLogn.trans (le_add_of_nonneg_left (hL n)))) hWp.le
    rw [he]
    exact (mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 2 * (ℓ n : ℝ))).trans_eq (by ring)

end NHBandPoisson
