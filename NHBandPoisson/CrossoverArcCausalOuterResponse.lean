module

public import NHBandPoisson.CrossoverArcFlatEdgeResponse
public import NHBandPoisson.CrossoverStaircaseInverse

/-! A weighted backward staircase has a small cyclic difference from
slowly varying rows and at most a diagonal and one cut row. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "Rotate" => finRotate (l+1)
local notation "Prev" => Equiv.symm (finRotate (l+1))
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverArcCausalOuter (v f : J→ℂ) : M :=
  Matrix.diagonal v*(crossoverStaircaseMinor (id:J→J) id).transpose*Matrix.diagonal f

private theorem arcForwardShift_mul_apply (A : M) (i j : J) :
    (ginibreForwardShiftComplex (l+1)*A) i j=A (Rotate i) j := by
  change (ginibreForwardShiftComplex (l+1) *ᵥ (A.col j)) i=_
  rw [ginibreForwardShiftComplex,Matrix.permMatrix_mulVec]
  rfl

private theorem arcBackwardShift_mul_apply (A : M) (i j : J) :
    ((ginibreForwardShiftComplex (l+1)).transpose*A) i j=A (Prev i) j := by
  change ((ginibreForwardShiftComplex (l+1)).transpose *ᵥ (A.col j)) i=_
  rw [ginibreForwardShiftComplex,Matrix.transpose_permMatrix,Matrix.permMatrix_mulVec]
  rfl

private theorem arcShift_sub_FrobeniusSq_eq (A : M) :
    HS ((1-ginibreForwardShiftComplex (l+1))*A)=HS ((1-(ginibreForwardShiftComplex (l+1)).transpose)*A) := by
  unfold ginibreComplexFrobeniusSq
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,arcForwardShift_mul_apply,arcBackwardShift_mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _=(∑ i : J,‖A (Prev i) j-A (Rotate (Prev i)) j‖^2) :=
      (Equiv.sum_comp Prev (fun i : J ↦ ‖A i j-A (Rotate i) j‖^2)).symm
    _=_ := by simp only [Equiv.apply_symm_apply,norm_sub_rev]

set_option maxHeartbeats 2600000 in
theorem ginibreComplexFrobeniusSq_crossoverArcCausalOuter_backwardDifference_le
    (v f : J→ℂ) {V F η : ℝ} (hV : ∀ i,‖v i‖≤V) (hF : ∀ i,‖f i‖≤F)
    (hη : ∀ i,‖v i-v (Rotate i)‖≤η) :
    HS ((1-(ginibreForwardShiftComplex (l+1)).transpose)*crossoverArcCausalOuter v f)≤
      2*((l+1:ℝ)^2*η^2*F^2+4*(l+1:ℝ)*V^2*F^2) := by
  let S := (crossoverStaircaseMinor (id:J→J) id).transpose
  let P := (ginibreForwardShiftComplex (l+1)).transpose
  let v₀ (i : J) := v (Prev i)
  let A := Matrix.diagonal (fun i ↦ v i-v₀ i)*S*Matrix.diagonal f
  let B := Matrix.diagonal v₀*((1-P)*S)*Matrix.diagonal f
  have hSlow (i : J) : ‖v i-v₀ i‖≤η := by
    simpa only [v₀,Equiv.apply_symm_apply,norm_sub_rev] using hη (Prev i)
  have hSplit : (1-P)*crossoverArcCausalOuter v f=A+B := by
    ext i j
    simp only [crossoverArcCausalOuter,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,
      P,arcBackwardShift_mul_apply,A,B,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,v₀]
    ring
  have hA (i j : J) : ‖A i j‖^2≤η^2*F^2 := by
    simp only [A,Matrix.mul_diagonal,Matrix.diagonal_mul,S,Matrix.transpose_apply,crossoverStaircaseMinor,id_eq]
    split_ifs
    · rw [mul_one,norm_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hSlow i) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hF j) 2) (sq_nonneg _) (sq_nonneg _)
    · simp; positivity
  have hA' : HS A≤(l+1:ℝ)^2*η^2*F^2 := by
    unfold ginibreComplexFrobeniusSq
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hA i j).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    ring
  let Z : M := Matrix.of (fun (i : J) (_ : J) ↦ if i=0 then 1 else 0)
  have hGrad : (1-P)*S=Z-1 := by
    have h := congrArg Matrix.transpose (crossoverStaircaseMinor_mul_cycleDifference (l:=l))
    rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_sub,Matrix.transpose_one] at h
    change (P-1)*S=1-Z at h
    simpa only [← Matrix.neg_mul,neg_sub] using congrArg Neg.neg h
  let B₀ := Matrix.diagonal v₀*Z*Matrix.diagonal f
  let B₁ := -(Matrix.diagonal v₀*Matrix.diagonal f)
  have hB : B=B₀+B₁ := by
    unfold B B₀ B₁
    rw [hGrad,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_eq_add_neg]
  have hB₀ (i j : J) : ‖B₀ i j‖^2≤(if i=0 then V^2*F^2 else 0) := by
    simp only [B₀,Matrix.mul_diagonal,Matrix.diagonal_mul,Z,Matrix.of_apply]
    split_ifs
    · rw [mul_one,norm_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hV _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hF j) 2) (sq_nonneg _) (sq_nonneg _)
    · simp
  have hB₁ (i j : J) : ‖B₁ i j‖^2≤(if i=j then V^2*F^2 else 0) := by
    simp only [B₁,Matrix.neg_apply,norm_neg,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply]
    split_ifs
    · rw [norm_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hV _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hF i) 2) (sq_nonneg _) (sq_nonneg _)
    · simp
  have hB₀' : HS B₀≤(l+1:ℝ)*V^2*F^2 := by
    unfold ginibreComplexFrobeniusSq
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hB₀ i j).trans_eq ?_
    simp [Nat.cast_succ,mul_assoc]
  have hB₁' : HS B₁≤(l+1:ℝ)*V^2*F^2 := by
    unfold ginibreComplexFrobeniusSq
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hB₁ i j).trans_eq ?_
    simp [Nat.cast_succ,mul_assoc]
  have hB' : HS B≤4*(l+1:ℝ)*V^2*F^2 := by
    rw [hB]
    exact (ginibreComplexFrobeniusSq_add_le B₀ B₁).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hB₀' hB₁') (by norm_num)).trans_eq (by ring))
  rw [hSplit]
  exact (ginibreComplexFrobeniusSq_add_le A B).trans
    (mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by norm_num))

theorem ginibreComplexFrobeniusSq_crossoverArcCausalOuter_flatResponse_sub_le
    (v f : J→ℂ) {V F η : ℝ} (hV : ∀ i,‖v i‖≤V) (hF : ∀ i,‖f i‖≤F)
    (hη : ∀ i,‖v i-v (Rotate i)‖≤η) :
    let K := ginibreFlatEdgeKernel (l+1)
    let A := crossoverArcCausalOuter v f
    HS (K⁻¹*A-(3/2:ℝ) • A)≤
      (2*‖K⁻¹‖^2/9)*((l+1:ℝ)^2*η^2*F^2+4*(l+1:ℝ)*V^2*F^2) := by
  intro K A
  have h := ginibreComplexFrobeniusSq_ginibreFlatEdgeKernel_inv_response_sub_le A
  dsimp only at h
  rw [arcShift_sub_FrobeniusSq_eq] at h
  have hBound := ginibreComplexFrobeniusSq_crossoverArcCausalOuter_backwardDifference_le v f hV hF hη
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hBound hBound) (by positivity)).trans_eq (by ring))

end NHBandPoisson
