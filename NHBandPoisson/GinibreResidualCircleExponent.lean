module

public import NHBandPoisson.GinibreRangeProjectionDeterminant

/-! A fixed Hilbert–Schmidt scale and an exponential transfer bound
produce a quadratic cost in the number of reset intervals. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem norm_det_ginibreLowRank_reset_le
    (T B : M) (d l : ℕ) {C y : ℝ} (hC : 1 ≤ C) (hy : 0 ≤ y)
    (hTrace : T.trace.re ≤ C*(1+y))
    (hHS : ginibreComplexFrobeniusSq T ≤ C*(1+y^2))
    (hRank : B.rank ≤ d*l) (hOp : ‖B‖ ≤ C^l*y) :
    ‖((1:M)+T+B).det‖ ≤ Real.exp ((4*C+(8+Real.log C)*d)*(1+(l:ℝ)^2+y^2)) := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hPow : 1 ≤ C^l := one_le_pow₀ hC
  have hBase : 1+‖B‖ ≤ C^l*(1+y) := by
    rw [mul_add,mul_one]
    exact add_le_add hPow hOp
  have hL : Real.log (1+‖B‖) ≤ (l:ℝ)*Real.log C+y := by
    calc
      _ ≤ Real.log (C^l*(1+y)) := Real.log_le_log (by positivity) hBase
      _ = (l:ℝ)*Real.log C+Real.log (1+y) := by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      _ ≤ _ := by
        refine add_le_add le_rfl ?_
        simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)
  have hR : (B.rank:ℝ) ≤ (d:ℝ)*(l:ℝ) := by exact_mod_cast hRank
  have hP : (1+‖B‖)^B.rank ≤ Real.exp (((d:ℝ)*(l:ℝ))*((l:ℝ)*Real.log C+y)) := by
    rw [← Real.exp_log (show (0:ℝ)<1+‖B‖ by positivity),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul hR hL (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))) (by positivity)
  have hY : y ≤ 1+y^2 := by nlinarith only [sq_nonneg (y-1/2)]
  have hEll : (l:ℝ) ≤ 1+(l:ℝ)^2 := by nlinarith only [sq_nonneg ((l:ℝ)-1/2)]
  have hCross : (l:ℝ)*y ≤ (l:ℝ)^2+y^2 := by
    nlinarith only [sq_nonneg ((l:ℝ)-y),sq_nonneg (l:ℝ),sq_nonneg y]
  let z := 1+(l:ℝ)^2+y^2
  have hTz : T.trace.re ≤ 2*C*z := hTrace.trans (by
    have h : 1+y ≤ 2*z := by unfold z; linarith only [hY,sq_nonneg (l:ℝ),sq_nonneg y]
    calc
      C*(1+y) ≤ C*(2*z) := mul_le_mul_of_nonneg_left h hC₀.le
      _ = _ := by ring)
  have hHz : ginibreComplexFrobeniusSq T ≤ C*z := hHS.trans
    (mul_le_mul_of_nonneg_left (by unfold z; linarith only [sq_nonneg (l:ℝ)]) hC₀.le)
  have hRz : (B.rank:ℝ) ≤ d*z := hR.trans
    (mul_le_mul_of_nonneg_left (by unfold z; linarith only [hEll,sq_nonneg y]) (by positivity))
  have hPz : ((d:ℝ)*(l:ℝ))*((l:ℝ)*Real.log C+y) ≤ (1+Real.log C)*d*z := by
    have h₁ : (l:ℝ)^2 ≤ z := by unfold z; linarith only [sq_nonneg y]
    have h₂ : (l:ℝ)*y ≤ z := by unfold z; linarith only [hCross]
    have h₃ := mul_le_mul_of_nonneg_right h₁ hlog
    calc
      _ = d*((l:ℝ)^2*Real.log C+(l:ℝ)*y) := by ring
      _ ≤ d*(z*Real.log C+z) := mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (by positivity)
      _ = _ := by ring
  refine (norm_det_ginibreLowRank T B).trans ?_
  refine (mul_le_mul_of_nonneg_right hP (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ ≤ (4*C+(8+Real.log C)*d)*z
  linarith only [hPz,hTz,hHz,hRz]

end NHBandPoisson
