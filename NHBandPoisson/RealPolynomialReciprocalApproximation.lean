module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic

/-! A truncated geometric series gives a one-sided polynomial approximation
to the reciprocal on a nonnegative bounded interval. -/

@[expose] public noncomputable section

open Polynomial Set

namespace NHBandPoisson

theorem exists_polynomial_reciprocal_approximation {U b : ℝ} (hU : 0 ≤ U) (hb : 0 ≤ b)
    {m : ℕ} (hm : 0 < m) :
    ∃ P : ℝ[X], P.degree < (m : WithBot ℕ) ∧
      ∀ x ∈ Icc (0:ℝ) U, 0 ≤ (1+b*x)⁻¹-P.eval x ∧
        (1+b*x)⁻¹-P.eval x ≤ (b*U/(1+b*U))^m := by
  let D := 1+b*U
  let R : ℝ[X] := C (b/D)*(C U-X)
  let P : ℝ[X] := C D⁻¹ * ∑ j ∈ Finset.range m, R^j
  have hD : 0 < D := by unfold D; positivity
  have hR : R.natDegree ≤ 1 := by
    unfold R
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sub_le_of_le (show (C U).natDegree ≤ 1 by simp)
      (show (X : ℝ[X]).natDegree ≤ 1 by simp)
  have hP : P.natDegree ≤ m-1 := by
    unfold P
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have h := natDegree_pow_le_of_le j hR
    simp only [mul_one] at h
    exact h.trans (by have := Finset.mem_range.mp hj; omega)
  have hm' : m-1 < m := by omega
  refine ⟨P,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hP.trans_lt hm')),?_⟩
  intro x hx
  let z := b*(U-x)/D
  let A := 1+b*x
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hb hx.1)
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hb (sub_nonneg.mpr hx.2)) hD.le
  have hzU : z ≤ b*U/D :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) hb) hD.le
  have hRz : R.eval x = z := by
    unfold R z
    rw [eval_mul,eval_C,eval_sub,eval_C,eval_X,div_mul_eq_mul_div]
  have hPz : P.eval x = D⁻¹ * ∑ j ∈ Finset.range m, z^j := by
    unfold P
    simp only [eval_mul,eval_C,eval_finsetSum,eval_pow,hRz]
  have hAz : A/D = 1-z := by unfold A D z; field_simp [hD.ne']; ring
  have hExact : P.eval x = (1-z^m)/A := by
    rw [hPz,eq_div_iff hA.ne',mul_assoc,mul_comm (∑ j ∈ Finset.range m, z^j) A,
      ← mul_assoc,← div_eq_inv_mul,hAz,mul_comm]
    exact geom_sum_mul_neg z m
  have he : A⁻¹-P.eval x = z^m/A := by
    rw [hExact,← one_div,← sub_div]
    congr 1
    ring
  change 0 ≤ A⁻¹-P.eval x ∧ A⁻¹-P.eval x ≤ _
  rw [he]
  exact ⟨div_nonneg (pow_nonneg hz _) hA.le,
    (div_le_self (pow_nonneg hz _) hA₁).trans (pow_le_pow_left₀ hz hzU m)⟩

end NHBandPoisson
