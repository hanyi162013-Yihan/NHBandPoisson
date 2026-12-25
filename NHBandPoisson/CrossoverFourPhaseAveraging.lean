module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! Fourth roots of unity project cubic monomials onto their balanced
phase charges, since a cubic charge has absolute value at most three. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

theorem complex_I_pow_mul_conj (n : ℕ) :
    Complex.I ^ n * conj (Complex.I ^ n) = 1 := by
  rw [map_pow, ← mul_pow, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_pow]

theorem complex_conj_I_pow (n : ℕ) : conj (Complex.I ^ n) = Complex.I ^ (3 * n) := by
  rw [map_pow, Complex.conj_I, pow_mul, Complex.I_pow_three]

theorem sum_complex_I_pow_mul (n : ℕ) :
    (∑ a : Fin 4, Complex.I ^ (n * a.val)) = if n % 4 = 0 then 4 else 0 := by
  simp only [pow_mul]
  rw [Complex.I_pow_eq_pow_mod n]
  let m := n % 4
  have hm : m < 4 := Nat.mod_lt _ (by decide)
  change (∑ a : Fin 4, (Complex.I ^ m) ^ a.val) = if m = 0 then 4 else 0
  interval_cases m <;> norm_num [Fin.sum_univ_four, pow_mul]
  have h : (-Complex.I) ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, neg_sq, Complex.I_sq, neg_one_mul, neg_neg]
  rw [h, neg_add_cancel]

theorem cubic_phase_exponent_mod_four_eq_zero_iff
    {p m : ℕ} (hp : p ≤ 3) (hm : m ≤ 3) :
    (p + 3 * m) % 4 = 0 ↔ p = m := by omega

end NHBandPoisson
