module

public import NHBandPoisson.UnitExponentialLogMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Integration by parts gives the recurrence for tilted second
logarithmic moments. Both boundary terms vanish. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem integral_unitExp_pow_mul_log_sq_succ (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 1) * Real.log x ^ 2 ∂expMeasure 1) =
      ((n + 1 : ℕ) : ℝ) * (∫ x : ℝ, x ^ n * Real.log x ^ 2 ∂expMeasure 1) +
        2 * ∫ x : ℝ, x ^ n * Real.log x ∂expMeasure 1 := by
  let F (x : ℝ) := x ^ (n + 1) * Real.log x ^ 2 * Real.exp (-x)
  let S (k : ℕ) (x : ℝ) := x ^ k * Real.log x ^ 2 * Real.exp (-x)
  let L (x : ℝ) := x ^ n * Real.log x * Real.exp (-x)
  let D (x : ℝ) := ((n + 1 : ℕ) : ℝ) * S n x + 2 * L x - S (n + 1) x
  have hF₀ : F 0 = 0 := by simp [F]
  have hZero : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← (Ioi_insert : insert (0 : ℝ) (Ioi 0) = Ici 0), continuousWithinAt_insert_self]
    change Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0))
    rw [hF₀]
    have hLog : Tendsto (fun x : ℝ ↦ Real.log x * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using
        tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
    have hP : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ n)) :=
      (continuous_id.pow n).continuousWithinAt
    have hE : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 (Real.exp (-0))) :=
      continuous_id.neg.rexp.continuousWithinAt
    have hT := (hP.mul (hLog.pow 2)).mul hE
    have hT' : Tendsto (fun x : ℝ ↦ x ^ n * (Real.log x * Real.sqrt x) ^ 2 * Real.exp (-x))
        (𝓝[>] 0) (𝓝 0) := by simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at hT; exact hT
    apply hT'.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    unfold F
    rw [mul_pow, Real.sq_sqrt hx.le, pow_succ]
    ring
  have hInf : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 3))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      unfold F
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx₀ := zero_lt_one.trans_le hx
      have hLog₀ : 0 ≤ Real.log x := Real.log_nonneg hx
      have hLog₁ : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx₀).trans (by linarith)
      have hPow := pow_le_pow_left₀ hLog₀ hLog₁ 2
      unfold F
      calc
        _ ≤ x ^ (n + 1) * x ^ 2 * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (pow_nonneg hx₀.le _)) (Real.exp_nonneg _)
        _ = x ^ (n + 3) * Real.exp (-x) := by rw [← pow_add]
  have hD (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt F (D x) x := by
    change 0 < x at hx
    have hP := (hasDerivAt_id x).pow (n + 1)
    have hLog := (Real.hasDerivAt_log hx.ne').pow 2
    have hE := (hasDerivAt_id x).neg.exp
    have h := (hP.mul hLog).mul hE
    convert h using 1
    · rfl
    · simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, id_eq, mul_one, Nat.add_sub_cancel,
        Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_neg, D, S, L]
      rw [pow_succ x n]
      field_simp
      ring
  have hS (k : ℕ) : IntegrableOn (S k) (Ioi 0) :=
    (integrable_unitExp_iff_integrableOn_Ioi _).mp (integrable_unitExp_pow_mul_log_sq k)
  have hL : IntegrableOn L (Ioi 0) :=
    (integrable_unitExp_iff_integrableOn_Ioi _).mp (integrable_unitExp_pow_mul_log n)
  have hInt : IntegrableOn D (Ioi 0) := (((hS n).const_mul _).add (hL.const_mul 2)).sub (hS (n + 1))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hZero hD hInt hInf
  rw [hF₀, sub_zero] at h
  change (∫ x : ℝ in Ioi 0, ((n + 1 : ℕ) : ℝ) * S n x + 2 * L x - S (n + 1) x) = 0 at h
  have e := integral_sub (((hS n).const_mul ((n + 1 : ℕ) : ℝ)).add (hL.const_mul 2)) (hS (n + 1))
  simp only [Pi.add_apply] at e
  rw [e, integral_add ((hS n).const_mul _) (hL.const_mul 2), integral_const_mul, integral_const_mul] at h
  have hP₀ : (∫ x : ℝ in Ioi 0, S n x) = ∫ x, x ^ n * Real.log x ^ 2 ∂expMeasure 1 :=
    (integral_unitExp_eq_Ioi _).symm
  have hP₁ : (∫ x : ℝ in Ioi 0, S (n + 1) x) = ∫ x, x ^ (n + 1) * Real.log x ^ 2 ∂expMeasure 1 :=
    (integral_unitExp_eq_Ioi _).symm
  have hLog : (∫ x : ℝ in Ioi 0, L x) = ∫ x, x ^ n * Real.log x ∂expMeasure 1 :=
    (integral_unitExp_eq_Ioi _).symm
  rw [hP₀, hP₁, hLog] at h
  exact sub_eq_zero.mp h |>.symm

end NHBandPoisson
