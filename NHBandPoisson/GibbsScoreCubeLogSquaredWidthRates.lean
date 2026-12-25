module

public import NHBandPoisson.GibbsPrefixTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The clipped comparison is small when ring length times the square
of the logarithm of width is little-o of width. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem gibbsIncrementRadius_log_cutoff_sq_le {δ W L : ℝ} (hδ : 0 < δ)
    (hW : Real.exp 1 ≤ W) :
    (gibbsIncrementRadius δ W L (2*Real.log W))^2 ≤
      (2*(1000/δ)^2*((2*L)^2+56))*(Real.log W/W) := by
  let a := 2*L/W
  let b := Real.sqrt (28*(2*Real.log W)/W)
  have hW₁ : 1 ≤ W := (Real.one_le_exp (by norm_num)).trans hW
  have hWp : 0 < W := zero_lt_one.trans_le hW₁
  have hLog : 1 ≤ Real.log W := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hW
  have hA : a^2 ≤ (2*L)^2*(Real.log W/W) := by
    have hInv : 1/W^2 ≤ Real.log W/W := by
      apply (le_div_iff₀ hWp).mpr
      have hd : 1/W ≤ Real.log W := (div_le_one hWp).mpr hW₁ |>.trans hLog
      convert hd using 1
      field_simp
    calc
      a^2 = (2*L)^2*(1/W^2) := by unfold a; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (sq_nonneg _)
  have hB : b^2 = 56*(Real.log W/W) := by
    unfold b
    rw [Real.sq_sqrt (by positivity [show (0:ℝ) ≤ Real.log W by linarith])]
    ring
  have he : gibbsIncrementRadius δ W L (2*Real.log W) = (1000/δ)*(a+b) := by
    unfold gibbsIncrementRadius a b
    ring
  have h := mul_le_mul_of_nonneg_left (show (a+b)^2 ≤ 2*(a^2+b^2) by nlinarith [sq_nonneg (a-b)])
    (sq_nonneg (1000/δ))
  rw [he,mul_pow]
  refine h.trans ?_
  rw [hB]
  have h' := mul_le_mul_of_nonneg_left (add_le_add hA (le_refl (56*(Real.log W/W))))
    (show 0 ≤ (1000/δ)^2*2 by positivity)
  exact (by nlinarith only [h'])

set_option maxHeartbeats 8100000 in
theorem scoreCubeClippedRates_of_logSquaredWidth {δ L C : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (ℓ : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n:ℝ)*(Real.log (W n))^2/W n) atTop (𝓝 0)) :
    let u (n : ℕ) := 2*Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
    let a (n : ℕ) := 24*(W n*C*(2*r n)^2+L)/(δ*Real.sqrt (W n))
    (∀ n, 0 ≤ u n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ℓ n:ℝ)*(a n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2*(ℓ n:ℝ)*Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r a
  let B := 2*(1000/δ)^2*((2*L)^2+56)
  let D := (24/δ)*(4*C*B+L)
  have hW₁ (n : ℕ) : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hLog (n : ℕ) : 1 ≤ Real.log (W n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hW n)
  have hu (n : ℕ) : 0 ≤ u n := mul_nonneg (by norm_num) (zero_le_one.trans (hLog n))
  have hr (n : ℕ) : 0 ≤ r n := by unfold r gibbsIncrementRadius; positivity [hWp n,hu n]
  have hR (n : ℕ) : (r n)^2 ≤ B*(Real.log (W n)/W n) :=
    gibbsIncrementRadius_log_cutoff_sq_le hδ (hW n)
  have hLogRate := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ))).tendsto_div_nhds_zero.comp hWidth
  have hLogBound : Tendsto (fun n ↦ B*(Real.log (W n)/W n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,Real.rpow_one] using hLogRate.const_mul B
  have hR₂ : Tendsto (fun n ↦ (r n)^2) atTop (𝓝 0) := squeeze_zero (fun _ ↦ sq_nonneg _) hR hLogBound
  have hR₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (hr _)] using
      (Real.continuous_sqrt.tendsto 0).comp hR₂
  refine ⟨hu,hR₀,?_,?_⟩
  · have hRate := hScale.const_mul (D^2)
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hRate
    have hCubic : W n*C*(2*r n)^2 ≤ 4*C*B*Real.log (W n) := by
      have h := mul_le_mul_of_nonneg_left (hR n) (show 0 ≤ 4*W n*C by positivity [hWp n])
      convert h using 1
      · ring
      · field_simp [(hWp n).ne']
    have hLinear : L ≤ L*Real.log (W n) := le_mul_of_one_le_right hL (hLog n)
    have hA : a n ≤ D*Real.log (W n)/Real.sqrt (W n) := by
      unfold a D
      calc
        _ ≤ (24/δ)*(4*C*B*Real.log (W n)+L*Real.log (W n))/Real.sqrt (W n) := by
          have h := mul_le_mul_of_nonneg_left (add_le_add hCubic hLinear) (show 0 ≤ 24/δ by positivity)
          refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq' ?_
          field_simp
        _ = _ := by ring
    have hA₀ : 0 ≤ a n := by unfold a; positivity [hWp n]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA 2) (Nat.cast_nonneg (ℓ n))
    refine h.trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt (hWp n).le]
    ring
  · have hRate := hScale.const_mul 2
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hRate
    have hExp : Real.exp (-(u n)) = ((W n)^2)⁻¹ := by
      change Real.exp (-(2*Real.log (W n))) = _
      rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (hWp n)]
    have hInv : ((W n)^2)⁻¹ ≤ (Real.log (W n))^2/W n := by
      rw [← one_div]
      refine (div_le_div_of_nonneg_left zero_le_one (hWp n)
        (by nlinarith [sq_nonneg (W n-1),hW₁ n])).trans ?_
      exact div_le_div_of_nonneg_right (one_le_pow₀ (hLog n)) (hWp n).le
    rw [hExp]
    exact (mul_le_mul_of_nonneg_left hInv (show 0 ≤ 2*(ℓ n:ℝ) by positivity)).trans_eq (by ring)

end NHBandPoisson
