module

public import NHBandPoisson.GibbsScoreCubeThirdPowerRates

/-! A cutoff large enough to contain the nonlinear ring with high
probability is still small enough for a single-coordinate refresh. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem gibbsCoordinateCubeRates {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (L : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    {A : ℝ} (hScale : ∀ᶠ n in atTop, (L n:ℝ)/W n ≤ A) :
    let u (n : ℕ) := (W n)^((1:ℝ)/9)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) M (u n)
    (∀ n, 0 < u n) ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ W n*(r n)^3) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Real.sqrt (W n)*r n) atTop atTop ∧
      Tendsto (fun n ↦ 2*(L n:ℝ)*Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r
  have hW₀ (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hu (n : ℕ) : 0 < u n := Real.rpow_pos_of_pos (hW₀ n) _
  have hr (n : ℕ) : 0 < r n := by
    unfold r gibbsIncrementRadius
    have h₁ : 0 ≤ 2*M/W n := div_nonneg (mul_nonneg (by norm_num) hM) (hW₀ n).le
    have h₂ : 0 < 28*u n/W n := div_pos (mul_pos (by norm_num) (hu n)) (hW₀ n)
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos h₁ (Real.sqrt_pos.mpr h₂))) hδ
  have hPower : Tendsto (fun n ↦ (W n)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hWidth
  have hOne : Tendsto (fun n ↦ (((fun _ : ℕ ↦ 1) n:ℕ):ℝ)/(W n)^((1:ℝ)/3)) atTop (𝓝 0) := by
    simpa only [Nat.cast_one,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hPower
  obtain ⟨_,hCubic,hRadius,_⟩ := scoreCubeRates_of_thirdPowerWidth hδ hM (fun _ ↦ 1) W hW hWidth hOne
  have hR : Tendsto r atTop (𝓝 0) := by
    simpa only [Nat.cast_one,one_mul] using hRadius
  have hR₃ : Tendsto (fun n ↦ W n*(r n)^3) atTop (𝓝 0) := by
    simpa only [Nat.cast_one,mul_one] using hCubic
  have hU : Tendsto u atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).comp hWidth
  have hHalf : Tendsto (fun n ↦ (1000/δ)*Real.sqrt (28*u n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (hU.const_mul_atTop (by norm_num : (0:ℝ)<28))).const_mul_atTop (by positivity)
  have hLarge : Tendsto (fun n ↦ Real.sqrt (W n)*r n) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hHalf
    have hEq : Real.sqrt (W n)*Real.sqrt (28*u n/W n) = Real.sqrt (28*u n) := by
      rw [← Real.sqrt_mul (hW₀ n).le]
      congr 1
      field_simp [(hW₀ n).ne']
    unfold r gibbsIncrementRadius
    rw [← hEq]
    have hE : Real.sqrt (W n)*(1000*(2*M/W n+Real.sqrt (28*u n/W n))/δ) =
        (1000/δ)*(Real.sqrt (W n)*(2*M/W n)+Real.sqrt (W n)*Real.sqrt (28*u n/W n)) := by ring
    rw [hE]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity [hW₀ n])) (by positivity)
  have h9 (n : ℕ) : (u n)^9 = W n := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul (hW₀ n).le]
    norm_num
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp hU).const_mul (2*A)
  rw [mul_zero] at h
  refine ⟨hu,hr,hR,hR₃,hLarge,squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h⟩
  filter_upwards [hScale] with n hn
  change 2*(L n:ℝ)*Real.exp (-(u n)) ≤ (2*A)*((u n)^9*Real.exp (-(u n)))
  rw [h9]
  have hn' := (div_le_iff₀ (hW₀ n)).mp hn
  have hmul := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2*Real.exp (-(u n)))
  calc
    _ = (2*Real.exp (-(u n)))*(L n:ℝ) := by ring
    _ ≤ (2*Real.exp (-(u n)))*(A*W n) := hmul
    _ = _ := by ring

end NHBandPoisson
