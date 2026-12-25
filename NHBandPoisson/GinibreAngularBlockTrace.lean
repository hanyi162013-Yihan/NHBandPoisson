module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic

/-! The inverse linear filter combines local derivative traces with scalar site coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

theorem trace_ginibreKronecker_one_mul (A : Matrix I I ℝ) (E : Matrix (I × K) (I × K) ℝ) :
    (((A ⊗ₖ (1 : Matrix K K ℝ))*E).trace) =
      ∑ i, ∑ j, A i j * ∑ a, E (j,a) (i,a) := by
  have hEntry (i : I) (a : K) :
      ((A ⊗ₖ (1 : Matrix K K ℝ))*E) (i,a) (i,a) = ∑ j, A i j*E (j,a) (i,a) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp [Matrix.one_apply,ite_mul,mul_ite]
  rw [Matrix.trace,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,hEntry,Finset.mul_sum]
  exact Finset.sum_comm

theorem trace_ginibreKronecker_one_mul_eq_zero (A : Matrix I I ℝ) (E : Matrix (I × K) (I × K) ℝ)
    (hE : ∀ i j, (∑ a, E (j,a) (i,a))=0) :
    (((A ⊗ₖ (1 : Matrix K K ℝ))*E).trace)=0 := by
  rw [trace_ginibreKronecker_one_mul]
  simp [hE]

theorem abs_trace_ginibreKronecker_one_mul_le (A : Matrix I I ℝ) (E : Matrix (I × K) (I × K) ℝ)
    {C : ℝ} (hC : 0≤C) (hA : ∀ i j, |A i j|≤C) :
    |((A ⊗ₖ (1 : Matrix K K ℝ))*E).trace| ≤
      C*∑ i, ∑ j, ∑ a, |E (j,a) (i,a)| := by
  rw [trace_ginibreKronecker_one_mul]
  calc
    _ ≤ ∑ i, |∑ j, A i j * ∑ a, E (j,a) (i,a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * ∑ a, E (j,a) (i,a)| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, C * ∑ a, |E (j,a) (i,a)| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hA i j) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hC
    _ = _ := by simp only [Finset.mul_sum]

theorem trace_ginibreCyclicJacobian_firstError_eq_zero [DecidableEq I]
    (A : Matrix I I ℝ) (E : Matrix (I × K) (I × K) ℝ)
    (hE : ∀ i j, (∑ a, E (j,a) (i,a))=0) :
    ((((A ⊗ₖ (1 : Matrix K K ℝ))⁻¹)*E).trace)=0 := by
  rw [Matrix.inv_kronecker,inv_one]
  exact trace_ginibreKronecker_one_mul_eq_zero A⁻¹ E hE

end NHBandPoisson
