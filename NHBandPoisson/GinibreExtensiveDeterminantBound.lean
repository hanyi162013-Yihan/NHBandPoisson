module

public import NHBandPoisson.GinibreExtensiveLogDet

/-! A local remainder enters the extensive determinant through its entry sum. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℂ

omit [Nonempty J] in
theorem norm_trace_mul_le_ginibreEntrySum (A R : M) :
    ‖(A*R).trace‖≤‖A‖*(∑ j, ∑ i, ‖R i j‖) := by
  rw [Matrix.trace,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_entry_le_ginibreL2OperatorNorm A j i) (norm_nonneg _)

theorem exists_ginibreExtensiveDeterminantPerturbation
    (A B R : M) (hA : IsUnit A.det) (hSmall : ‖A⁻¹*(B+R)‖≤1/2) :
    ∃ z : ℂ, (A+B+R).det=A.det*Complex.exp z ∧
      ‖z-(A⁻¹*B).trace‖≤
        ‖A⁻¹‖*(∑ j, ∑ i, ‖R i j‖)+2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq (B+R) := by
  let E := A⁻¹*(B+R)
  let z := ginibreAffineDetLog E
  obtain ⟨hExp,hErr⟩ := exp_and_norm_ginibreAffineDetLog E hSmall
  have hFactor : A*((1:M)+E)=A+B+R := by
    unfold E
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv _ hA,Matrix.one_mul,add_assoc]
  refine ⟨z,?_,?_⟩
  · rw [← hFactor,Matrix.det_mul,← hExp]
  have hSplit : z-(A⁻¹*B).trace=z-E.trace+(A⁻¹*R).trace := by
    simp only [E,Matrix.mul_add,Matrix.trace_add]
    abel
  rw [hSplit]
  calc
    _ ≤ ‖z-E.trace‖+‖(A⁻¹*R).trace‖ := norm_add_le _ _
    _ ≤ 2*ginibreComplexFrobeniusSq E+‖A⁻¹‖*(∑ j, ∑ i, ‖R i j‖) :=
      add_le_add hErr (norm_trace_mul_le_ginibreEntrySum A⁻¹ R)
    _ ≤ _ := by
      rw [add_comm, mul_assoc]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_mul_le A⁻¹ (B+R)) (by norm_num)) _

end NHBandPoisson
