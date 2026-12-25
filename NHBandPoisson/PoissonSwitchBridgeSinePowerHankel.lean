module

public import NHBandPoisson.PoissonSwitchBridgeSinePowerSums

/-! Strict Hankel inequalities for the omitted sine-variance power
sums come from a nonconstant positive weighted variance. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem strictAnti_poissonSwitchBridgeSineVariance : StrictAnti poissonSwitchBridgeSineVariance := by
  intro k l hkl
  rw [poissonSwitchBridgeSineVariance_eq_div_sq,poissonSwitchBridgeSineVariance_eq_div_sq]
  have h : (k:ℝ)+1 < (l:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ hkl
  exact div_lt_div_of_pos_left (div_pos poissonSwitchVarianceRate_pos (by positivity))
    (by positivity) (pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0))

theorem poissonSwitchBridgeSineVariancePowerTail_hankel_pos {q : ℕ} (hq : 0 < q) (N : ℕ) :
    0 < poissonSwitchBridgeSineVariancePowerTail q N*
      poissonSwitchBridgeSineVariancePowerTail (q+2) N-(poissonSwitchBridgeSineVariancePowerTail (q+1) N)^2 := by
  let S (j : ℕ) := poissonSwitchBridgeSineVariancePowerTail (q+j) N
  let x (n : ℕ) := poissonSwitchBridgeSineVariance (N+n)
  let m := S 1/S 0
  let Y (n : ℕ) := (x n)^q*(x n-m)^2
  have h₀ : 0 < S 0 := poissonSwitchBridgeSineVariancePowerTail_pos hq N
  have hX (n : ℕ) : 0 < x n := poissonSwitchBridgeSineVariance_pos (N+n)
  have hS (j : ℕ) : Summable (fun n ↦ (x n)^(q+j)) :=
    summable_poissonSwitchBridgeSineVariance_pow_tail (by omega) N
  have he (n : ℕ) : Y n = (x n)^(q+2)-(2*m)*(x n)^(q+1)+m^2*(x n)^(q+0) := by
    unfold Y
    rw [pow_add (x n) q 2,pow_add (x n) q 1,pow_add (x n) q 0]
    ring
  have hY : Summable Y :=
    (((hS 2).sub ((hS 1).mul_left (2*m))).add ((hS 0).mul_left (m^2))).congr fun n ↦ (he n).symm
  have hSum : (∑' n, Y n) = S 2-(2*m)*S 1+m^2*S 0 := by
    simp_rw [he]
    rw [((hS 2).sub ((hS 1).mul_left (2*m))).tsum_add (((hS 0).mul_left (m^2))),
      (hS 2).tsum_sub ((hS 1).mul_left (2*m)),tsum_mul_left,tsum_mul_left]
    rfl
  have hStrict : x 1 < x 0 := strictAnti_poissonSwitchBridgeSineVariance (by omega : N+0 < N+1)
  have hNe : ∃ n : ℕ, x n ≠ m := by
    by_cases h : x 0 = m
    · exact ⟨1,hStrict.ne.trans_eq h⟩
    · exact ⟨0,h⟩
  obtain ⟨n,hn⟩ := hNe
  have hYn : 0 < Y n := mul_pos (pow_pos (hX n) _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  have hPos : 0 < ∑' n, Y n :=
    hYn.trans_le (by
      simpa only [Finset.sum_singleton] using hY.sum_le_tsum {n} (fun i _ ↦
        mul_nonneg (pow_nonneg (hX i).le _) (sq_nonneg _)))
  change 0 < S 0*S 2-(S 1)^2
  calc
    0 < S 0*(∑' n, Y n) := mul_pos h₀ hPos
    _ = _ := by rw [hSum]; unfold m; field_simp [h₀.ne']; ring

end NHBandPoisson.PlanarPoissonSample
