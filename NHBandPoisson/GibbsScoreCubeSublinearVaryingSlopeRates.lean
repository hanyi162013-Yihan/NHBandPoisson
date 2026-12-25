module

public import NHBandPoisson.GibbsScoreCubeSublinearWidthRates

/-! The logarithmic score cutoff also works when the prefactor
Lipschitz constant grows with the width. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem scoreCubeClippedRates_of_boundedWidth_varyingSlope {δ : ℝ} (hδ : 0 < δ)
    (ℓ : ℕ → ℕ) (W L : ℕ → ℝ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    {A B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hScale : ∀ᶠ n in atTop, (ℓ n : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, (ℓ n : ℝ) * L n ^ 2 / W n ≤ B₀) :
    let u (n : ℕ) := 2 * Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
    let T (n : ℕ) := Real.sqrt (W n) * r n
    (∀ᶠ n in atTop, 0 < u n) ∧ (∀ᶠ n in atTop, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T n ^ 3 / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2 * (ℓ n : ℝ) * Real.exp (-(u n))) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, L n < W n / 2) := by
  intro u r T
  let s (n : ℕ) := Real.sqrt (W n)
  let y (n : ℕ) := L n / s n
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hW n)
  have hs₂ (n : ℕ) : s n ^ 2 = W n := Real.sq_sqrt (hW n).le
  have hY₂ : ∀ᶠ n in atTop, (y n) ^ 2 ≤ B₀ := by
    filter_upwards [hSlope] with n hn
    have hM : 1 ≤ (ℓ n : ℝ) := by exact_mod_cast hℓ n
    unfold y
    rw [div_pow, hs₂]
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hM) (hW n).le).trans hn
  have hY : ∀ᶠ n in atTop, y n ≤ Real.sqrt B₀ := by
    filter_upwards [hY₂] with n hn
    exact Real.le_sqrt_of_sq_le hn
  have hU : ∀ᶠ n in atTop, 1 ≤ Real.log (W n) := by
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hn
  have hu : ∀ᶠ n in atTop, 0 < u n := hU.mono fun _ hn ↦ mul_pos (by norm_num) (by linarith only [hn])
  have hr : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hu] with n hn
    have hA : 0 ≤ 2 * L n / W n := div_nonneg (mul_nonneg (by norm_num) (hL n)) (hW n).le
    have hB : 0 < 28 * u n / W n := div_pos (mul_pos (by norm_num) hn) (hW n)
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hA (Real.sqrt_pos.mpr hB))) hδ
  let B := 2 * (1000 / δ) ^ 2 * (4 * B₀ + 56)
  have hT₂ : ∀ᶠ n in atTop, (T n) ^ 2 ≤ B * Real.log (W n) := by
    filter_upwards [hU, hY₂] with n hn hy
    have hLog : 0 ≤ Real.log (W n) := zero_le_one.trans hn
    let v := Real.sqrt (56 * Real.log (W n))
    have hv₂ : v ^ 2 = 56 * Real.log (W n) := Real.sq_sqrt (by positivity)
    have hSqrt : s n * Real.sqrt (28 * u n / W n) = v := by
      rw [← Real.sqrt_mul (hW n).le]
      congr 1
      unfold u
      field_simp [(hW n).ne']
      ring
    have ht : T n = (1000 / δ) * (2 * y n + v) := by
      unfold T r gibbsIncrementRadius
      change s n * (1000 * (2 * L n / W n + Real.sqrt (28 * u n / W n)) / δ) = _
      rw [show s n * (1000 * (2 * L n / W n + Real.sqrt (28 * u n / W n)) / δ) =
          (1000 / δ) * (2 * (s n * (L n / W n)) + s n * Real.sqrt (28 * u n / W n)) by ring,
        hSqrt]
      have h := hs₂ n
      rw [← h]
      unfold y
      field_simp [(hs n).ne']
    rw [ht, mul_pow]
    refine (mul_le_mul_of_nonneg_left (show (2 * y n + v) ^ 2 ≤ 2 * ((2 * y n) ^ 2 + v ^ 2) by
      nlinarith only [sq_nonneg (2 * y n - v)]) (sq_nonneg (1000 / δ))).trans ?_
    rw [hv₂]
    have hB := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4 * B₀ by positivity)
    have h := mul_le_mul_of_nonneg_left (show 2 * ((2 * y n) ^ 2 + 56 * Real.log (W n)) ≤
      2 * (4 * B₀ + 56) * Real.log (W n) by nlinarith only [hy, hB]) (sq_nonneg (1000 / δ))
    exact h.trans_eq (by unfold B; ring)
  have hLogRate : Tendsto (fun n ↦ Real.log (W n) / W n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp hWidth
  have hR₂ : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝 0) := by
    have h := hLogRate.const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ h
    filter_upwards [hT₂] with n hn
    have h := div_le_div_of_nonneg_right hn (hW n).le
    have hEq : (T n) ^ 2 / W n = (r n) ^ 2 := by
      unfold T
      rw [mul_pow, Real.sq_sqrt (hW n).le]
      field_simp [(hW n).ne']
    rwa [hEq, mul_div_assoc] at h
  have hR : Tendsto r atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hR₂
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hr] with n hn
    exact Real.sqrt_sq hn.le
  refine ⟨hu, hr, hR, ?_, ?_, ?_⟩
  · have hLogHalf : Tendsto (fun n ↦ Real.log (W n) / s n) atTop (𝓝 0) := by
      simpa only [s, Function.comp_def, Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    have hLogSq : Tendsto (fun n ↦ Real.log (W n) ^ 2 / W n) atTop (𝓝 0) := by
      have h := hLogHalf.pow 2
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
      exact h.congr fun n ↦ by rw [div_pow, hs₂]
    have h := (tendsto_inv_atTop_zero.comp hWidth).add (hLogSq.const_mul (B ^ 2))
    simp only [mul_zero, add_zero, Function.comp_apply] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [hr] with n hn
      exact div_nonneg (pow_nonneg (mul_nonneg (hs n).le hn.le) _) (hW n).le
    · filter_upwards [hr, hT₂] with n hn ht
      have hT₀ : 0 ≤ T n := mul_nonneg (hs n).le hn.le
      have hb : T n ^ 3 ≤ 1 + (T n ^ 2) ^ 2 := by
        rcases le_total (T n) 1 with ht' | ht'
        · have hp := pow_le_pow_left₀ hT₀ ht' 3
          norm_num at hp
          linarith only [hp, sq_nonneg (T n ^ 2)]
        · have hp := mul_le_mul_of_nonneg_left ht' (pow_nonneg hT₀ 3)
          nlinarith only [hp]
      have hm := pow_le_pow_left₀ (sq_nonneg (T n)) ht 2
      exact (div_le_div_of_nonneg_right (hb.trans (add_le_add (le_refl (1 : ℝ)) hm)) (hW n).le).trans_eq (by ring)
  · have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (2 * A)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h
    filter_upwards [hScale] with n hn
    have hE : Real.exp (-(u n)) = (W n ^ 2)⁻¹ := by
      unfold u
      rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (hW n)]
    rw [hE]
    change 2 * (ℓ n : ℝ) * (W n ^ 2)⁻¹ ≤ (2 * A) * (W n)⁻¹
    calc
      _ = 2 * ((ℓ n : ℝ) / W n) * (W n)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (inv_nonneg.mpr (hW n).le)
  · have hYL := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)).const_mul (Real.sqrt B₀)
    rw [mul_zero] at hYL
    filter_upwards [hY, hYL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hy hn
    have he : y n * (s n)⁻¹ = L n / W n := by
      unfold y
      rw [← hs₂]
      ring
    have hb : y n * (s n)⁻¹ < 1 / 2 :=
      (mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (hs n).le)).trans_lt hn
    rw [he] at hb
    exact ((div_lt_iff₀ (hW n)).mp hb).trans_eq (by ring)

theorem scoreCubeClippedRates_of_sublinearWidth_varyingSlope {δ : ℝ} (hδ : 0 < δ)
    (ℓ : ℕ → ℕ) (W L : ℕ → ℝ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n : ℝ) / W n) atTop (𝓝 0))
    (hSlope : Tendsto (fun n ↦ (ℓ n : ℝ) * L n ^ 2 / W n) atTop (𝓝 0)) :
    let u (n : ℕ) := 2 * Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
    let T (n : ℕ) := Real.sqrt (W n) * r n
    (∀ᶠ n in atTop, 0 < u n) ∧ (∀ᶠ n in atTop, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T n ^ 3 / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2 * (ℓ n : ℝ) * Real.exp (-(u n))) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, L n < W n / 2) := by
  exact scoreCubeClippedRates_of_boundedWidth_varyingSlope hδ ℓ W L hℓ hW hL hWidth
    (A := 1) (B₀ := 1) zero_le_one
    ((hScale.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
    ((hSlope.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)

end NHBandPoisson
