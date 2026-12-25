module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Fin

/-! # Summing the chronological codimension failure budgets -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_geometric_probability_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ i : Fin n, r ^ i.val) ≤ 1 / (1 - r) := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [geom_sum_mul_neg]
  have hPow := pow_nonneg hr0 n
  linarith

theorem chronological_exponential_sum_bound {a : ℝ} (ha : 0 < a) {w q : ℕ} (hq : q ≤ w) :
    (∑ n : Fin (w - q), Real.exp (-a * (w - n.val : ℕ))) ≤
      Real.exp (-a * q) / (1 - Real.exp (-a)) := by
  let e : Equiv.Perm (Fin (w - q)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hIndex (i : Fin (w - q)) : w - (e i).val = q + 1 + i.val := by
    change w - i.rev.val = q + 1 + i.val
    rw [Fin.val_rev]
    have hi := i.isLt
    omega
  have hReindex : (∑ n : Fin (w - q), Real.exp (-a * (w - n.val : ℕ))) =
      Real.exp (-a * (q + 1 : ℕ)) * ∑ i : Fin (w - q), (Real.exp (-a)) ^ i.val := by
    calc
      _ = ∑ i : Fin (w - q), Real.exp (-a * (w - (e i).val : ℕ)) := (Equiv.sum_comp e _).symm
      _ = ∑ i : Fin (w - q), Real.exp (-a * (q + 1 : ℕ)) * (Real.exp (-a)) ^ i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hIndex, Nat.cast_add, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hFactor : Real.exp (-a * (q + 1 : ℕ)) ≤ Real.exp (-a * q) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  rw [hReindex]
  have h := mul_le_mul hFactor (finite_geometric_probability_sum_le hr0 hr1 (w - q))
    (Finset.sum_nonneg (fun i _ => pow_nonneg hr0 _)) (Real.exp_pos _).le
  simpa only [one_div, div_eq_mul_inv, one_mul] using h

end PeriodicBands
