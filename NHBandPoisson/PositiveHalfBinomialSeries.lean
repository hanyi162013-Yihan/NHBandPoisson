module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Tactic

/-! The positive coefficients of the reciprocal square-root series. -/

@[expose] public noncomputable section

open Polynomial
open scoped ENNReal

namespace NHBandPoisson

def reciprocalSqrtSeriesCoefficient (n : ℕ) : ℝ :=
  Ring.choose ((1/2:ℝ)+(n:ℝ)-1) n

theorem reciprocalSqrtSeriesCoefficient_zero : reciprocalSqrtSeriesCoefficient 0 = 1 := by
  simp [reciprocalSqrtSeriesCoefficient]

theorem reciprocalSqrtSeriesCoefficient_pos (n : ℕ) : 0 < reciprocalSqrtSeriesCoefficient n := by
  have hP (j : ℕ) : 0 < (ascPochhammer ℕ j).smeval (1/2:ℝ) := by
    rw [ascPochhammer_smeval_eq_eval]
    induction j with
    | zero => simp
    | succ j hj =>
      rw [ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast]
      have h : 0 < (1/2:ℝ)+(j:ℝ) := by positivity
      exact mul_pos hj h
  unfold reciprocalSqrtSeriesCoefficient
  rw [Ring.choose_eq_smul,descPochhammer_smeval_eq_ascPochhammer,
    show (1/2:ℝ)+(n:ℝ)-1-(n:ℝ)+1 = 1/2 by ring,smul_eq_mul]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)) (hP n)

theorem hasSum_reciprocalSqrtSeries {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun n : ℕ ↦ reciprocalSqrtSeriesCoefficient n*z^n) (1/Real.sqrt (1-z)) := by
  have hBall : z ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,abs_of_nonneg hz]
    have := ENNReal.ofReal_lt_ofReal_iff (p:=z) zero_lt_one
    simpa only [ENNReal.ofReal_one] using this.mpr hz'
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum hBall
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,reciprocalSqrtSeriesCoefficient,
    Real.sqrt_eq_rpow] using h

end NHBandPoisson
