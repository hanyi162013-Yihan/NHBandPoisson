module

public import NHBandPoisson.GinibreJacobianSchurNorm
public import NHBandPoisson.GinibreJacobianFrobenius
public import NHBandPoisson.GinibreAngularBlockTrace

/-! Row, column, and trace estimates for the two local derivative blocks at each site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def ginibreCyclicJacobianBlock (σ : I ≃ I) (B : I → Matrix K K ℝ) :
    Matrix (I × K) (I × K) ℝ :=
  Matrix.of fun i j ↦ if j.1=σ i.1 then B i.1 i.2 j.2 else 0

omit [DecidableEq K] in
theorem sum_ginibreCyclicJacobianBlock_row (σ : I ≃ I) (B : I → Matrix K K ℝ)
    (f : ℝ → ℝ) (hf : f 0=0) (i : I) (a : K) :
    (∑ j : I × K, f (ginibreCyclicJacobianBlock σ B (i,a) j)) = ∑ b, f (B i a b) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
  · simp [ginibreCyclicJacobianBlock]
  · intro j _ hj
    simp [ginibreCyclicJacobianBlock,hj,hf]

omit [DecidableEq K] in
theorem sum_ginibreCyclicJacobianBlock_col (σ : I ≃ I) (B : I → Matrix K K ℝ)
    (f : ℝ → ℝ) (hf : f 0=0) (j : I) (b : K) :
    (∑ i : I × K, f (ginibreCyclicJacobianBlock σ B i (j,b))) =
      ∑ a, f (B (σ.symm j) a b) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem (σ.symm j) (Finset.mem_univ _)]
  · simp [ginibreCyclicJacobianBlock]
  · intro i _ hi
    have h : j≠σ i := by
      intro e
      apply hi
      rw [e,Equiv.symm_apply_apply]
    simp [ginibreCyclicJacobianBlock,h,hf]

omit [DecidableEq K] in
theorem ginibreRealFrobeniusSq_cyclicJacobianBlock (σ : I ≃ I) (B : I → Matrix K K ℝ) :
    ginibreRealFrobeniusSq (ginibreCyclicJacobianBlock σ B) =
      ∑ i, ginibreRealFrobeniusSq (B i) := by
  unfold ginibreRealFrobeniusSq
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [sum_ginibreCyclicJacobianBlock_row σ B (fun x ↦ x^2) (by norm_num)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem trace_ginibreKronecker_one_mul_cyclicJacobianBlock (A : Matrix I I ℝ)
    (σ : I ≃ I) (B : I → Matrix K K ℝ) :
    (((A ⊗ₖ (1:Matrix K K ℝ))*ginibreCyclicJacobianBlock σ B).trace) =
      ∑ i, A (σ i) i*(B i).trace := by
  rw [trace_ginibreKronecker_one_mul,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
  · simp only [ginibreCyclicJacobianBlock,Matrix.of_apply,ite_true,Matrix.trace,Matrix.diag_apply]
  · intro j _ hj
    simp [ginibreCyclicJacobianBlock,hj]

theorem l2_norm_ginibreCyclicJacobianBlock_le (σ : I ≃ I) (B : I → Matrix K K ℝ)
    {C : ℝ} (hC : 0≤C) (hB : ∀ i a b, |B i a b|≤C) :
    ‖ginibreCyclicJacobianBlock σ B‖ ≤ (Fintype.card K:ℝ)*C := by
  apply l2_norm_le_ginibreSchurTest _ (by positivity)
  · intro x
    obtain ⟨i,a⟩ := x
    rw [sum_ginibreCyclicJacobianBlock_row σ B abs (abs_zero)]
    exact (Finset.sum_le_sum fun b _ ↦ hB i a b).trans_eq (by simp [nsmul_eq_mul])
  · intro x
    obtain ⟨j,b⟩ := x
    rw [sum_ginibreCyclicJacobianBlock_col σ B abs (abs_zero)]
    exact (Finset.sum_le_sum fun a _ ↦ hB (σ.symm j) a b).trans_eq (by simp [nsmul_eq_mul])

omit [DecidableEq I] in
theorem ginibreRealFrobeniusSq_add_le (A B : Matrix I I ℝ) :
    ginibreRealFrobeniusSq (A+B)≤2*(ginibreRealFrobeniusSq A+ginibreRealFrobeniusSq B) := by
  unfold ginibreRealFrobeniusSq
  simp only [Matrix.add_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (A i j-B i j)]

end NHBandPoisson
