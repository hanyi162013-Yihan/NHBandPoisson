module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # An elementary entropy bound for the number of sparse supports

One binomial term is at most the whole positive expansion. Comparing
`(1+k/w)^w` with `exp(k)` avoids a separate factorial estimate.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem binomial_term_le_one_add_pow {w k : ℕ} (hkw : k ≤ w) {a : ℝ} (ha : 0 ≤ a) :
    (w.choose k : ℝ) * a ^ k ≤ (a + 1) ^ w := by
  rw [add_pow]
  have h := Finset.single_le_sum (s := Finset.range (w + 1))
    (f := fun j => a ^ j * (1 : ℝ) ^ (w - j) * (w.choose j : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkw))
  simpa only [one_pow, mul_one, mul_comm] using h

theorem binomial_support_entropy_bound {w k : ℕ} (hw : 0 < w) (hk : 0 < k) (hkw : k ≤ w) :
    (w.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 - Real.log ((k : ℝ) / w))) := by
  have hwReal : 0 < (w : ℝ) := by exact_mod_cast hw
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  let a : ℝ := (k : ℝ) / w
  have ha : 0 < a := div_pos hkReal hwReal
  have hTerm := binomial_term_le_one_add_pow hkw ha.le
  have hPow := pow_le_pow_left₀ (by linarith : 0 ≤ a + 1) (Real.add_one_le_exp a) w
  have hExp : (a + 1) ^ w ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul] at hPow
    have hMul : (w : ℝ) * a = k := by dsimp only [a]; field_simp
    rwa [hMul] at hPow
  have hCancel : Real.exp ((k : ℝ) * (1 - Real.log a)) * a ^ k = Real.exp (k : ℝ) := by
    have hAPow : a ^ k = Real.exp ((k : ℝ) * Real.log a) := by
      rw [Real.exp_nat_mul, Real.exp_log ha]
    rw [hAPow, ← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos ha k)).mp
  exact (hTerm.trans hExp).trans_eq hCancel.symm

theorem sparse_support_entropy_tendsto_zero {α : Type*} {l : Filter α} {p : α → ℝ}
    (hp : Filter.Tendsto p l (nhds 0)) :
    Filter.Tendsto (fun x => p x * (1 - Real.log (p x))) l (nhds 0) := by
  have hLog := Real.continuous_mul_log.continuousAt.tendsto.comp hp
  have h := hp.sub hLog
  simpa only [Function.comp_apply, zero_mul, sub_zero, mul_sub, mul_one] using h

end PeriodicBands
