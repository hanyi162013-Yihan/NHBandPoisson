module

public import NHBandPoisson.OpenPathCompensatedEnergy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The terminal angle changes the Gibbs law through an explicit logistic
function of the final log increment. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def kernelTerminalAngularRate (q u : ℝ) : ℝ := 3 * q / (1 + Real.exp (-u))

theorem kernelTerminalAngularRate_zero (q : ℝ) : kernelTerminalAngularRate q 0 = 3 * q / 2 := by
  norm_num [kernelTerminalAngularRate]

theorem kernelTerminalAngularRate_nonneg {q : ℝ} (hq : 0 ≤ q) (u : ℝ) :
    0 ≤ kernelTerminalAngularRate q u := by unfold kernelTerminalAngularRate; positivity

theorem hasDerivAt_kernelTerminalAngularRate (q u : ℝ) :
    HasDerivAt (kernelTerminalAngularRate q) (3 * q * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2) u := by
  have hExp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
    have hNeg : HasDerivAt (fun v : ℝ ↦ -v) (-1) u := (hasDerivAt_id u).neg
    have h := (Real.hasDerivAt_exp (-u)).comp u hNeg
    change HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (Real.exp (-u) * -1) u at h
    simpa only [mul_neg, mul_one] using h
  have hDen : HasDerivAt (fun v : ℝ ↦ 1 + Real.exp (-v)) (-Real.exp (-u)) u := hExp.const_add 1
  have hPos : 0 < 1 + Real.exp (-u) := by positivity
  have h := (hasDerivAt_const u (3 * q)).div hDen hPos.ne'
  change HasDerivAt (kernelTerminalAngularRate q) _ u at h
  simpa only [zero_mul, mul_neg, zero_sub, neg_neg] using h

theorem abs_kernelTerminalAngularRate_sub_le {q : ℝ} (hq : 0 ≤ q) (u v : ℝ) :
    |kernelTerminalAngularRate q u - kernelTerminalAngularRate q v| ≤ (3 * q / 4) * |u - v| := by
  have hDeriv (x : ℝ) : ‖deriv (kernelTerminalAngularRate q) x‖ ≤ 3 * q / 4 := by
    rw [(hasDerivAt_kernelTerminalAngularRate q x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + Real.exp (-x)) ^ 2)).mpr
    have h : 4 * Real.exp (-x) ≤ (1 + Real.exp (-x)) ^ 2 := by
      nlinarith only [sq_nonneg (Real.exp (-x) - 1)]
    have hMul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * q / 4)
    linarith only [hMul]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (x := v) (y := u)
      (fun x _ ↦ (hasDerivAt_kernelTerminalAngularRate q x).differentiableAt)
      (fun x _ ↦ hDeriv x) convex_univ (Set.mem_univ _) (Set.mem_univ _)

/-- Half the homogeneous terminal energy suffices to keep the remaining
angle rate strictly below the exponential cost of the beta density. -/
theorem kernelTerminalAngularRate_twoFifths_le_endpointEnergy (u : ℝ) :
    kernelTerminalAngularRate (2 / 5) u ≤ 24 / 25 + openPathEndpointCompensatedEnergy (2 / 5) (-u) / 2 := by
  let D := 1 + Real.exp (-u)
  let x := D⁻¹
  have hD : 0 < D := by unfold D; positivity
  have hD₁ : 1 < D := by unfold D; linarith only [Real.exp_pos (-u)]
  have hx : 0 < x := inv_pos.mpr hD
  have hx₁ : x < 1 := inv_lt_one_of_one_lt₀ hD₁
  have hy : 0 < 1 - x := sub_pos.mpr hx₁
  have hProd : 1 - x = Real.exp (-u) * x := by
    unfold x D
    field_simp [(show 0 < 1 + Real.exp (-u) by positivity).ne']
    ring
  have hLog : u = Real.log x - Real.log (1 - x) := by
    rw [hProd, Real.log_mul (Real.exp_ne_zero _) hx.ne', Real.log_exp]
    ring
  have hLogx : Real.log D = -Real.log x := by unfold x; rw [Real.log_inv, neg_neg]
  have hRate : kernelTerminalAngularRate (2 / 5) u = (6 / 5) * x := by
    unfold kernelTerminalAngularRate x D
    rw [div_eq_mul_inv]
    congr 1
    norm_num
  have hEnergy : openPathEndpointCompensatedEnergy (2 / 5) (-u) =
      -Real.log x - Real.log 2 + (6 / 5) * (x - 1 / 2) + u / 5 := by
    unfold openPathEndpointCompensatedEnergy openPathEndpointEnergy ratioEnergy
    simp only [one_mul, zero_mul, Real.exp_zero, show (1 + 1 : ℝ) = 2 by norm_num]
    change Real.log (D / 3) + (2 / 5) * (3 / D - 1) -
      (Real.log (2 / 3) + (2 / 5) * (3 / 2 - 1)) - (2 - 3 * (2 / 5)) / 4 * -u = _
    rw [Real.log_div hD.ne' (by norm_num), Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num),
      hLogx, div_eq_mul_inv 3 D]
    unfold x
    ring
  have hLogTwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hLogNine : Real.log (9 / 10 : ℝ) ≤ -1 / 10 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  have hLogOne : Real.log (1 / 10 : ℝ) ≤ -2 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 10)).mpr
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have he : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
    rw [he]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_nonneg (sub_nonneg.mpr Real.exp_one_lt_three.le) (by positivity : 0 ≤ Real.exp 1 + 3)]
  have hUpperX : Real.log x ≤ -1 / 10 + (10 / 9) * x - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 9 / 10))
    rw [Real.log_div hx.ne' (by norm_num)] at h
    linarith only [h, hLogNine]
  have hUpperY : Real.log (1 - x) ≤ -2 + 10 * (1 - x) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 1 / 10))
    rw [Real.log_div hy.ne' (by norm_num)] at h
    linarith only [h, hLogOne]
  rw [hRate, hEnergy, hLog]
  linarith only [hUpperX, hUpperY, hLogTwo, hx₁]

end NHBandPoisson
