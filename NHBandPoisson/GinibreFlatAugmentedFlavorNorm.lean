module

public import NHBandPoisson.GinibreFlatAugmentedInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Adding an identity on the internal space preserves the flat
site-edge inverse bound, independently of the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators

namespace NHBandPoisson

variable {I F : Type*} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

omit [DecidableEq I] in
private theorem ginibre_mulVec_kronecker_one (A : Matrix I I ℂ) (x : I × F → ℂ)
    (i : I) (f : F) :
    ((A ⊗ₖ (1 : Matrix F F ℂ))*ᵥ x) (i,f)=(A*ᵥ(fun j : I ↦ x (j,f))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

set_option maxHeartbeats 1600000 in
theorem l2_norm_ginibreKronecker_one_le (A : Matrix I I ℂ) :
    ‖A ⊗ₖ (1 : Matrix F F ℂ)‖≤‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  let z : EuclideanSpace ℂ (I × F) := (EuclideanSpace.equiv (I × F) ℂ).symm
    ((A ⊗ₖ (1 : Matrix F F ℂ))*ᵥ x)
  change ‖z‖≤‖A‖*‖x‖
  let y (f : F) : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (fun j ↦ x.ofLp (j,f))
  let w (f : F) : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (A*ᵥ y f)
  have hz (i : I) (f : F) : z.ofLp (i,f)=(w f).ofLp i := ginibre_mulVec_kronecker_one A x.ofLp i f
  have hSq (v : EuclideanSpace ℂ (I × F)) : ‖v‖^2=∑ f : F, ∑ i : I, ‖v.ofLp (i,f)‖^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type,Finset.sum_comm]
  apply (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp
  rw [hSq z,mul_pow,hSq x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  have hi := pow_le_pow_left₀ (norm_nonneg (w f)) (A.l2_opNorm_mulVec (y f)) 2
  rw [mul_pow,EuclideanSpace.norm_eq (w f),EuclideanSpace.norm_eq (y f),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hi
  have hy (i : I) : (y f).ofLp i=x.ofLp (i,f) := rfl
  simp only [hy] at hi
  simpa only [hz] using hi

theorem ginibreKronecker_one_det_inv (A : Matrix I I ℂ) (hA : IsUnit A.det) :
    IsUnit (A ⊗ₖ (1 : Matrix F F ℂ)).det ∧
      (A ⊗ₖ (1 : Matrix F F ℂ))⁻¹=A⁻¹ ⊗ₖ (1 : Matrix F F ℂ) := by
  have h : (A ⊗ₖ (1 : Matrix F F ℂ))*(A⁻¹ ⊗ₖ (1 : Matrix F F ℂ))=1 := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_nonsing_inv _ hA,Matrix.mul_one,Matrix.one_kronecker_one]
  exact ⟨Matrix.isUnit_det_of_right_inverse h,Matrix.inv_eq_right_inv h⟩

end NHBandPoisson
