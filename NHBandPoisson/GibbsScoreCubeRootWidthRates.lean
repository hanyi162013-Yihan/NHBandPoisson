module

public import NHBandPoisson.GibbsPrefixTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The logarithmic score cube has vanishing exterior mass at the
root-width length scale, and the quadratic score error on that cube
is negligible after multiplying by square root of width. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 5700000 in
theorem scoreCubeMomentRates_of_rootWidth {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (ℓ : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ (ℓ n:ℝ)/Real.sqrt (W n)) atTop (𝓝 0)) :
    let u (n : ℕ) := 2*Real.log (W n)
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
    (∀ n, 0 ≤ u n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Real.sqrt (W n)*(r n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 2*(ℓ n:ℝ)*Real.exp (-(u n))) atTop (𝓝 0) := by
  intro u r
  let t (n : ℕ) := Real.sqrt (W n)
  have hW₁ (n : ℕ) : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have ht (n : ℕ) : 1 ≤ t n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (hW₁ n)
  have hT (n : ℕ) : 0 < t n := zero_lt_one.trans_le (ht n)
  have hT2 (n : ℕ) : (t n)^2 = W n := Real.sq_sqrt (hWp n).le
  have hLog (n : ℕ) : 0 ≤ Real.log (W n) := Real.log_nonneg (hW₁ n)
  have hu (n : ℕ) : 0 ≤ u n := mul_nonneg (by norm_num) (hLog n)
  have hr (n : ℕ) : 0 ≤ r n := by unfold r gibbsIncrementRadius; positivity [hWp n,hu n]
  have hTTop : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hInv : Tendsto (fun n ↦ (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTTop
  have hLogRate : Tendsto (fun n ↦ Real.log (W n)/t n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).tendsto_div_nhds_zero.comp hWidth
    simpa only [Function.comp_def,← Real.sqrt_eq_rpow,t] using h
  have hLead : Tendsto (fun n ↦ (2*L)^2*(t n)⁻¹^3+56*(Real.log (W n)/t n)) atTop (𝓝 0) := by
    have h := ((hInv.pow 3).const_mul ((2*L)^2)).add (hLogRate.const_mul 56)
    simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero] using h
  have hMoment : Tendsto (fun n ↦ t n*(r n)^2) atTop (𝓝 0) := by
    let C := 2*(1000/δ)^2
    have hRate := hLead.const_mul C
    rw [mul_zero] at hRate
    refine squeeze_zero (fun n ↦ by positivity [hT n,hr n]) (fun n ↦ ?_) hRate
    let a := 2*L/W n
    let b := Real.sqrt (28*u n/W n)
    have hb : b^2 = 56*Real.log (W n)/W n := by
      unfold b u
      rw [Real.sq_sqrt (by positivity [hWp n,hLog n])]
      ring
    have hR : r n = (1000/δ)*(a+b) := by unfold r gibbsIncrementRadius a b; ring
    have hSum : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
    have hEq : (t n)*(a^2+b^2) = (2*L)^2*(t n)⁻¹^3+56*(Real.log (W n)/t n) := by
      rw [hb]
      unfold a
      rw [← hT2]
      field_simp [(hT n).ne']
    calc
      _ = ((1000/δ)^2*t n)*(a+b)^2 := by rw [hR,mul_pow]; ring
      _ ≤ ((1000/δ)^2*t n)*(2*(a^2+b^2)) :=
        mul_le_mul_of_nonneg_left hSum (by positivity [hT n])
      _ = _ := by rw [← hEq]; unfold C; ring
  have hR : Tendsto r atTop (𝓝 0) := by
    have hR₂ : Tendsto (fun n ↦ (r n)^2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ le_mul_of_one_le_left (sq_nonneg _) (ht n)) hMoment
    have h := (Real.continuous_sqrt.tendsto 0).comp hR₂
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (hr _)] using h
  refine ⟨hu,hR,hMoment,?_⟩
  have hRate := hScale.const_mul 2
  rw [mul_zero] at hRate
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hRate
  have hW2 : t n ≤ (W n)^2 := by
    rw [← hT2,← pow_mul]
    simpa only [pow_one] using pow_le_pow_right₀ (ht n) (by decide : (1:ℕ) ≤ 2*2)
  have hExp : Real.exp (-(u n)) = ((W n)^2)⁻¹ := by
    change Real.exp (-(2*Real.log (W n))) = _
    rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (hWp n)]
  have hInv' : ((W n)^2)⁻¹ ≤ 1/t n := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (hT n) hW2
  rw [hExp]
  exact (mul_le_mul_of_nonneg_left hInv' (show 0 ≤ 2*(ℓ n:ℝ) by positivity)).trans_eq (by ring)

end NHBandPoisson
