module

public import NHBandPoisson.CrossoverCenterPositiveSkewGauge
public import NHBandPoisson.CrossoverCenterHermitianPositiveLag

/-! Site transpose separates the symmetric Hermitian mass tangent
from the skew edge tangent in the first trace-square. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "S" => J⊕J
local notation "B" => Matrix S S ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)
local notation "G" => ginibreFlatAugmentedSiteEdge (l+1) 0
local notation "K" => G ⊗ₖ (1:P)

theorem transpose_ginibreCenterFlatAugmented :
    (ginibreFlatAugmentedSiteEdge (l+1) 0)ᵀ=ginibreFlatAugmentedSiteEdge (l+1) 0 := by
  have hEdge : (ginibreFlatEdgeKernel (l+1))ᵀ=ginibreFlatEdgeKernel (l+1) := by
    simp only [ginibreFlatEdgeKernel,ginibreCycleAveragingComplex,Matrix.transpose_smul,
      Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_transpose]
    rw [add_right_comm]
  rw [ginibreFlatAugmentedSiteEdge,Matrix.fromBlocks_transpose]
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,Complex.ofReal_one,one_smul,zero_smul,
    star_zero,neg_zero,Matrix.transpose_one,Matrix.transpose_zero,hEdge]

theorem transpose_inv_ginibreCenterFlatAugmented :
    ((ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹)ᵀ=(ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,transpose_ginibreCenterFlatAugmented]

theorem ginibreCenterFlatInverse_edge_one_eq_neg_one :
    (ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹ (.inr 1) (.inr 0)=
      (ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹ (.inr (-1)) (.inr 0) := by
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  have h : G⁻¹ (.inr 1) (.inr 0)=G⁻¹ (.inr 0) (.inr 1) :=
    congrArg (fun A : B ↦ A (.inr 0) (.inr 1)) transpose_inv_ginibreCenterFlatAugmented
  rw [h]
  simpa only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_false,add_neg_cancel] using
    ginibreFlatAugmentedSiteEdge_inv_offset 0 hG false false 1 (-1)

theorem crossoverCenterScalarEdgeOffset_transpose (d : J) (f : J→ℂ) :
    (crossoverCenterScalarEdgeOffset d f)ᵀ=crossoverCenterScalarEdgeOffset (-d) (fun i ↦ f (i-d)) := by
  ext i j
  cases i <;> cases j <;> simp only [Matrix.transpose_apply,crossoverCenterScalarEdgeOffset_apply]
  rename_i i j
  have h : i=j+d ↔ j=i+ -d := by
    rw [← sub_eq_add_neg,eq_comm (a:=j),sub_eq_iff_eq_add]
  simp only [h]
  by_cases hj : j=i+ -d
  · simp only [hj,ite_true,sub_eq_add_neg]
  · simp only [hj,ite_false]

set_option maxHeartbeats 7000000 in
theorem crossoverCenterScalarPositiveLinear_transpose (b : J→ℝ) :
    (crossoverCenterScalarPositiveLinear b)ᵀ=crossoverCenterScalarPositiveLinear b := by
  have hNext (i : J) : i+1=next i := (finRotate_apply i).symm
  have hPrev (i : J) : i-1=prev i := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,sub_add_cancel]
  simp only [crossoverCenterScalarPositiveLinear,Matrix.transpose_add,crossoverCenterScalarEdgeOffset_transpose,
    neg_zero,sub_zero,neg_neg,sub_neg_eq_add,hPrev,hNext,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  abel

private def skewSingle (i : J) : B :=
  Matrix.single (.inr i) (.inr (next i)) 1-Matrix.single (.inr (next i)) (.inr i) 1

private theorem skewSingle_transpose (i : J) : (skewSingle i)ᵀ= -skewSingle i := by
  simp only [skewSingle,Matrix.transpose_sub,Matrix.transpose_single,neg_sub]

set_option maxHeartbeats 9500000 in
private theorem crossoverCenterPositiveSkewLinear_eq_sum_single (U : J→M) :
    crossoverCenterPositiveSkewLinear U=
      ∑ i, skewSingle i ⊗ₖ (((1/18:ℂ) • U i) ⊗ₖ (1:M)) := by
  have hNext (i : J) : i+1=next i := (finRotate_apply i).symm
  have hPrev (i : J) : i+ -1=prev i := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  unfold crossoverCenterPositiveSkewLinear ginibreShiftedBlockPerturbation
  simp only [ginibreSiteEdgeLabel,hNext,hPrev,Bool.false_eq_true,ite_false]
  have hShift := Equiv.sum_comp next (fun i : J ↦ Matrix.single (.inr i : S) (.inr (prev i) : S) (1:ℂ) ⊗ₖ
    (((-(1/18):ℂ) • U (prev i)) ⊗ₖ (1:M)))
  rw [← hShift]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply,skewSingle,neg_smul]
  ext ⟨a,u,v⟩ ⟨b,x,y⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply]
  ring

private theorem trace_centerSymmetric_mul_skew (A T D : Matrix S S ℂ)
    (hA : Aᵀ=A) (hT : Tᵀ=T) (hD : Dᵀ= -D) : ((A*T)*(A*D)).trace=0 := by
  have h : ((A*T)*(A*D)).trace= -((A*T)*(A*D)).trace := by
    nth_rw 1 [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul,hA,hT,hD,Matrix.neg_mul,Matrix.trace_neg]
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm D]
    repeat rw [Matrix.mul_assoc]
  linear_combination h/2

set_option maxHeartbeats 12500000 in
theorem trace_ginibreCenterInverse_mul_hermitian_skew_pair (x : J→HermitianMatrixCoordinates (k+1))
    (U : J→M) :
    ((K⁻¹*crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • hermitianMatrixOfCoordinates (x i)))*
      (K⁻¹*crossoverCenterPositiveSkewLinear U)).trace=0 := by
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  have hB := crossoverCenterPositiveMatrixLinear_hermitian_frobenius (l:=l)
    (fun p i ↦ crossoverFrameFrobeniusReadout (x i) p)
  simp only [crossoverCompactFrobeniusCoordinates_frameReadout] at hB
  rw [hB,crossoverCenterPositiveSkewLinear_eq_sum_single,(ginibreKronecker_one_det_inv G hG).2,
    Matrix.mul_sum,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.trace_sum,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    Matrix.one_mul,trace_centerSymmetric_mul_skew _ _ _ transpose_inv_ginibreCenterFlatAugmented
      (crossoverCenterScalarPositiveLinear_transpose _) (skewSingle_transpose _),zero_mul,Finset.sum_const_zero]

def crossoverCenterPositiveSkewLag (h : J) : ℂ :=
  let f (j : J) := G⁻¹ (.inr j) (.inr 0)
  (f (h+1)*f (1-h)-2*f h*f (-h)+f (h-1)*f (-h-1))/324

private theorem trace_centerInverse_mul_single_pair (a b c d : S) :
    ((G⁻¹*Matrix.single a b 1)*(G⁻¹*Matrix.single c d 1)).trace=G⁻¹ d a*G⁻¹ b c := by
  rw [← Matrix.mul_assoc,Matrix.trace_mul_single]
  simp only [show MulOpposite.op (1:ℂ)=(1:ℂᵐᵒᵖ) from rfl,one_smul]
  rw [Matrix.mul_apply,Finset.sum_eq_single b,Matrix.mul_single_apply_same,mul_one]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne 1 _ _ _ _ hj _,zero_mul]
  · exact fun hj ↦ (hj (Finset.mem_univ _)).elim

set_option maxHeartbeats 12000000 in
private theorem trace_centerInverse_mul_skewSingle_pair (i h : J) :
    ((G⁻¹*skewSingle i)*(G⁻¹*skewSingle (i+h))).trace=324*crossoverCenterPositiveSkewLag h := by
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  let f (j : J) := G⁻¹ (.inr j) (.inr 0)
  have hOff (i j : J) : G⁻¹ (.inr j) (.inr i)=f (j-i) := by
    have he : i+(j-i)=j := by abel
    simpa only [f,ginibreSiteEdgeLabel,Bool.false_eq_true,ite_false,he] using
      ginibreFlatAugmentedSiteEdge_inv_offset 0 hG false false i (j-i)
  simp only [skewSingle,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
    trace_centerInverse_mul_single_pair,hOff,finRotate_apply]
  change f (i+h+1-i)*f (i+1-(i+h))-f (i+h+1-(i+1))*f (i-(i+h))-
      (f (i+h-i)*f (i+1-(i+h+1))-f (i+h-(i+1))*f (i-(i+h+1)))=
      324*((f (h+1)*f (1-h)-2*f h*f (-h)+f (h-1)*f (-h-1))/324)
  rw [show i+h+1-i=h+1 by abel,show i+1-(i+h)=1-h by abel,show i+h-i=h by abel,
    show i+1-(i+h+1)= -h by abel,show i+h+1-(i+1)=h by abel,show i-(i+h)= -h by abel,
    show i+h-(i+1)=h-1 by abel,show i-(i+h+1)= -h-1 by abel]
  ring

set_option maxHeartbeats 11500000 in
theorem trace_sq_ginibreCenterInverse_mul_positiveSkewLinear (U : J→M) :
    ((K⁻¹*crossoverCenterPositiveSkewLinear U)^2).trace =
      ((k+1:ℕ):ℂ)*∑ h : J,crossoverCenterPositiveSkewLag h*∑ i : J,(U i*U (i+h)).trace := by
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  rw [pow_two,crossoverCenterPositiveSkewLinear_eq_sum_single,(ginibreKronecker_one_det_inv G hG).2]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.one_mul,
    Matrix.trace_one,Fintype.card_fin,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  simp only [Finset.mul_sum]
  have hShift (i : J) (f : J→ℂ) : (∑ j,f j)=∑ h : J,f (i+h) :=
    (Equiv.sum_comp (Equiv.addLeft i) f).symm
  have hSub (i : J) :
      (∑ j : J, ((G⁻¹*skewSingle i)*(G⁻¹*skewSingle j)).trace *
        (((1/18:ℂ)*(1/18))*((U i*U j).trace)*((k+1:ℕ):ℂ))) =
      ∑ h : J, ((k+1:ℕ):ℂ)*crossoverCenterPositiveSkewLag h*(U i*U (i+h)).trace := by
    rw [hShift i]
    apply Finset.sum_congr rfl
    intro h _
    rw [trace_centerInverse_mul_skewSingle_pair]
    ring
  calc
    _ = ∑ i : J,∑ h : J,((k+1:ℕ):ℂ)*crossoverCenterPositiveSkewLag h*(U i*U (i+h)).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hSub i]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.trace_mul_comm (G⁻¹*skewSingle j) (G⁻¹*skewSingle i),
        Matrix.trace_mul_comm (U j) (U i)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro i _
      ring

end NHBandPoisson
