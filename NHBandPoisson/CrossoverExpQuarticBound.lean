module

public import NHBandPoisson.GinibreMatrixExponentialTaylor

/-! The norm remainder after the fourth term of the exponential
series is controlled uniformly on the closed unit ball. -/

@[expose] public noncomputable section

open NormedSpace

namespace NHBandPoisson

theorem norm_crossoverExp_sub_quartic_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (X : A) (hX : ‖X‖≤1) :
    ‖exp X-(1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3+(1/24:ℝ) • X^4)‖≤Real.exp 1*‖X‖^5 := by
  let u (n : ℕ) := ((n.factorial:ℝ)⁻¹) • X^n
  let e (n : ℕ) := (n.factorial:ℝ)⁻¹
  have hu : Summable u := expSeries_summable' X
  have huN : Summable (fun n ↦ ‖u n‖) := norm_expSeries_summable' X
  have hTail : Summable (fun n ↦ ‖u (n+5)‖) := (summable_nat_add_iff 5).mpr huN
  have he : HasSum e (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e,one_pow,smul_eq_mul,mul_one] using exp_series_hasSum_exp' (𝕂:=ℝ) (1:ℝ)
  have hPoly : (∑ n ∈ Finset.range 5,u n)=1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3+(1/24:ℝ) • X^4 := by
    norm_num [Finset.sum_range_succ,u,Nat.factorial,one_div]
  have hExp : exp X-(1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3+(1/24:ℝ) • X^4)=∑' n,u (n+5) := by
    rw [← hPoly,← (exp_series_hasSum_exp' (𝕂:=ℝ) X).tsum_eq]
    change (∑' n,u n)-(∑ n ∈ Finset.range 5,u n)=_
    rw [← hu.sum_add_tsum_nat_add 5,add_sub_cancel_left]
  rw [hExp]
  refine (norm_tsum_le_tsum_norm hTail).trans ?_
  have hm (n : ℕ) : ‖u (n+5)‖≤‖X‖^5*e n := by
    have hFac : 0<(n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hFac' : (n.factorial:ℝ)≤((n+5).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n 5)
    have hInv : ((n+5).factorial:ℝ)⁻¹≤(n.factorial:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hFac hFac'
    have hPow : ‖X‖^(n+5)≤‖X‖^5 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 5) (pow_le_one₀ (norm_nonneg _) hX)
    unfold u e
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((n+5).factorial:ℝ)⁻¹*‖X‖^(n+5) := by
        exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)
      _ ≤ (n.factorial:ℝ)⁻¹*‖X‖^5 := mul_le_mul hInv hPow (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have h := hTail.tsum_le_tsum hm (he.summable.mul_left (‖X‖^5))
  rw [tsum_mul_left,he.tsum_eq,mul_comm] at h
  exact h

end NHBandPoisson
