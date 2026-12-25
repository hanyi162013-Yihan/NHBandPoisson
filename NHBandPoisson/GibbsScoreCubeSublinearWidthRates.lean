module

public import NHBandPoisson.GibbsScoreCubeLogSquaredWidthRates

/-! At sublinear length the score cutoff controls both Gaussian
concentration and the exterior probability. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem scoreCubeClippedRates_of_sublinearWidth {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (ℓ : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n : ℝ) / W n) atTop (𝓝 0)) :
    let u (n : ℕ) := 2 * Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
    let T (n : ℕ) := Real.sqrt (W n) * r n
    (∀ n, 0 < u n) ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T n ^ 3 / W n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2 * (ℓ n : ℝ) * Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r T
  let B := 2 * (1000 / δ) ^ 2 * ((2 * L) ^ 2 + 56)
  have hW₁ (n : ℕ) : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hLog (n : ℕ) : 1 ≤ Real.log (W n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hW n)
  have hu (n : ℕ) : 0 < u n := mul_pos (by norm_num) (zero_lt_one.trans_le (hLog n))
  have hr (n : ℕ) : 0 < r n := by
    unfold r gibbsIncrementRadius
    have hA : 0 ≤ 2 * L / W n := div_nonneg (mul_nonneg (by norm_num) hL) (hWp n).le
    have hB : 0 < 28 * u n / W n := div_pos (mul_pos (by norm_num) (hu n)) (hWp n)
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hA (Real.sqrt_pos.mpr hB))) hδ
  have hR (n : ℕ) : (r n) ^ 2 ≤ B * (Real.log (W n) / W n) :=
    gibbsIncrementRadius_log_cutoff_sq_le hδ (hW n)
  have hLogRate := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero.comp hWidth
  have hLogBound : Tendsto (fun n ↦ B * (Real.log (W n) / W n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, Real.rpow_one] using hLogRate.const_mul B
  have hR₂ : Tendsto (fun n ↦ (r n) ^ 2) atTop (𝓝 0) := squeeze_zero (fun _ ↦ sq_nonneg _) hR hLogBound
  have hR₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (hr _).le] using
      (Real.continuous_sqrt.tendsto 0).comp hR₂
  refine ⟨hu, hr, hR₀, ?_, ?_⟩
  · have hLogHalf : Tendsto (fun n ↦ Real.log (W n) / Real.sqrt (W n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp hWidth
    have hLogSq : Tendsto (fun n ↦ Real.log (W n) ^ 2 / W n) atTop (𝓝 0) := by
      have h := hLogHalf.pow 2
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
      exact h.congr fun n ↦ by rw [div_pow, Real.sq_sqrt (hWp n).le]
    have hT₀ (n : ℕ) : 0 ≤ T n := by unfold T; positivity [hr n]
    have hT₂ (n : ℕ) : (T n) ^ 2 ≤ B * Real.log (W n) := by
      unfold T
      rw [mul_pow, Real.sq_sqrt (hWp n).le]
      refine (mul_le_mul_of_nonneg_left (hR n) (hWp n).le).trans_eq ?_
      field_simp [(hWp n).ne']
    have h := (tendsto_inv_atTop_zero.comp hWidth).add (hLogSq.const_mul (B ^ 2))
    simp only [mul_zero, add_zero, Function.comp_apply] at h
    refine squeeze_zero (fun n ↦ div_nonneg (pow_nonneg (hT₀ n) _) (hWp n).le) (fun n ↦ ?_) h
    have hb : T n ^ 3 ≤ 1 + (T n ^ 2) ^ 2 := by
      rcases le_total (T n) 1 with ht | ht
      · have hp := pow_le_pow_left₀ (hT₀ n) ht 3
        norm_num at hp
        linarith only [hp, sq_nonneg (T n ^ 2)]
      · have hp := mul_le_mul_of_nonneg_left ht (pow_nonneg (hT₀ n) 3)
        nlinarith only [hp]
    have hm := pow_le_pow_left₀ (sq_nonneg (T n)) (hT₂ n) 2
    refine (div_le_div_of_nonneg_right (hb.trans (add_le_add (le_refl (1 : ℝ)) hm)) (hWp n).le).trans_eq ?_
    ring
  · have h := hScale.const_mul (2 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h
    have hE : Real.exp (-(u n)) = (W n ^ 2)⁻¹ := by
      unfold u
      rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (hWp n)]
    have hInv : (W n ^ 2)⁻¹ ≤ (W n)⁻¹ :=
      inv_anti₀ (hWp n) (le_self_pow₀ (hW₁ n) (by decide : (2 : ℕ) ≠ 0))
    rw [hE]
    exact (mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 2 * (ℓ n : ℝ))).trans_eq (by ring)

end NHBandPoisson
