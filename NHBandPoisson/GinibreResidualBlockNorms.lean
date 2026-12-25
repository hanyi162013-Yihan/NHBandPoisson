module

public import NHBandPoisson.GinibreSparseTransferBounds
public import NHBandPoisson.GinibreDeterminantTraceBound

/-! Both halves of the residual use the same complex grade parameter.
The Frobenius norm and localized trace reduce to bounds on the upper block. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ

def ginibreResidualOffDiagonal (U : M) : N :=
  Matrix.fromBlocks (0 : M) U (-Uᴴ) (0 : M)

omit [Fintype I] in
theorem ginibreResidualOffDiagonal_add (U V : M) :
    ginibreResidualOffDiagonal (U+V) = ginibreResidualOffDiagonal U+ginibreResidualOffDiagonal V := by
  rw [ginibreResidualOffDiagonal,ginibreResidualOffDiagonal,ginibreResidualOffDiagonal,Matrix.fromBlocks_add]
  simp only [zero_add,Matrix.conjTranspose_add,neg_add]

theorem ginibreTrace_fromBlocks {A B : Type*} [Fintype A] [Fintype B]
    (U : Matrix A A ℂ) (V : Matrix A B ℂ) (X : Matrix B A ℂ) (Y : Matrix B B ℂ) :
    (Matrix.fromBlocks U V X Y).trace = U.trace+Y.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]

theorem ginibreComplexFrobeniusSq_residualOffDiagonal (U : M) :
    ginibreComplexFrobeniusSq (ginibreResidualOffDiagonal U) = 2*ginibreComplexFrobeniusSq U := by
  simp only [ginibreComplexFrobeniusSq,ginibreResidualOffDiagonal,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,Matrix.neg_apply,Matrix.conjTranspose_apply,norm_neg,norm_star,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_comm (f:=fun (j i : I) ↦ ‖U j i‖^2),two_mul]

theorem trace_mul_ginibreResidualOffDiagonal (K : N) (U : M) :
    (K*ginibreResidualOffDiagonal U).trace = (K.toBlocks₂₁*U).trace-(K.toBlocks₁₂*Uᴴ).trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks K]
  rw [ginibreResidualOffDiagonal,Matrix.fromBlocks_multiply,ginibreTrace_fromBlocks]
  simp only [Matrix.mul_zero,add_zero,Matrix.mul_neg,Matrix.trace_neg,sub_eq_add_neg,add_comm]

theorem norm_trace_mul_ginibreSparseOffDiagonal_le (A V : M) (K : N) (s : ℕ)
    (hS : ∀ i : I, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : ∀ i j, ‖V i j‖ ≤ B)
    (hCol : ∀ j, (∑ i : I, ‖K.toBlocks₂₁ i j‖) ≤ C)
    (hRow : ∀ j, (∑ i : I, ‖K.toBlocks₁₂ j i‖) ≤ C) :
    ‖(K*ginibreResidualOffDiagonal (A*V)).trace‖ ≤
      2*Real.sqrt ((Fintype.card I:ℝ)*(s:ℝ)*B^2*C^2*(Aᴴ*A).trace.re) := by
  let x := (Fintype.card I:ℝ)*(s:ℝ)*B^2*C^2*(Aᴴ*A).trace.re
  have h₁ : ‖(K.toBlocks₂₁*(A*V)).trace‖ ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (sq_norm_trace_ginibreSparse_mul_le A V K.toBlocks₂₁ s hS hB hC hV hCol)
  have hCol' (j : I) : (∑ i : I, ‖K.toBlocks₁₂ᴴ i j‖) ≤ C := by
    simpa only [Matrix.conjTranspose_apply,norm_star] using hRow j
  have h₂ : ‖(K.toBlocks₁₂*(A*V)ᴴ).trace‖ ≤ Real.sqrt x := by
    have hNorm : ‖(K.toBlocks₁₂*(A*V)ᴴ).trace‖=‖(K.toBlocks₁₂ᴴ*(A*V)).trace‖ := by
      rw [← norm_star (x := (K.toBlocks₁₂*(A*V)ᴴ).trace), ← Matrix.trace_conjTranspose,
        Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]
    rw [hNorm]
    exact Real.le_sqrt_of_sq_le (sq_norm_trace_ginibreSparse_mul_le A V K.toBlocks₁₂ᴴ s hS hB hC hV hCol')
  rw [trace_mul_ginibreResidualOffDiagonal]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem ginibreComplexFrobeniusSq_sparseOffDiagonal_le (A V : M) (s : ℕ)
    (hS : ∀ i : I, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B : ℝ} (hB : 0 ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ B) :
    ginibreComplexFrobeniusSq (ginibreResidualOffDiagonal (A*V)) ≤
      2*(Fintype.card I:ℝ)*(s:ℝ)*B^2*(Aᴴ*A).trace.re := by
  rw [ginibreComplexFrobeniusSq_residualOffDiagonal,ginibreComplexFrobeniusSq_eq_trace_re]
  have h := mul_le_mul_of_nonneg_left (trace_re_ginibreSparse_mul_energy_le A V s hS hB hV)
    (by norm_num : (0:ℝ) ≤ 2)
  exact h.trans_eq (by ring)

end NHBandPoisson
