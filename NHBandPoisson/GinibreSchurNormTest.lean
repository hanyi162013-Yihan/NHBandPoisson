module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Row and column sums bound the Euclidean operator norm independently of dimension. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem l2_norm_le_ginibreComplexSchurTest (A : M) {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hrow : ∀ i, ∑ j, ‖A i j‖≤R) (hcol : ∀ j, ∑ i, ‖A i j‖≤C) :
    ‖A‖≤Real.sqrt (R*C) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
  have hRow (i : I) : ‖(A *ᵥ fun j ↦ x j) i‖^2≤R*(∑ j, ‖A i j‖*‖x j‖^2) := by
    have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I)
      (f:=fun j ↦ ‖A i j‖) (g:=fun j ↦ ‖A i j‖*‖x j‖^2) (r:=fun j ↦ ‖A i j‖*‖x j‖)
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_of_eq (by ring))
    have ht : ‖(A *ᵥ fun j ↦ x j) i‖≤∑ j, ‖A i j‖*‖x j‖ := by
      rw [Matrix.mulVec_apply,dotProduct]
      simpa only [Matrix.row,norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j*x j)
    exact ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hs).trans
      (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hR hC),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖(A *ᵥ fun j ↦ x j) i‖^2)≤(R*C)*(∑ j, ‖x j‖^2)
  calc
    _ ≤ ∑ i, R*(∑ j, ‖A i j‖*‖x j‖^2) := Finset.sum_le_sum fun i _ ↦ hRow i
    _ = R*(∑ j, (∑ i, ‖A i j‖)*‖x j‖^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ R*(∑ j, C*‖x j‖^2) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]

end NHBandPoisson
