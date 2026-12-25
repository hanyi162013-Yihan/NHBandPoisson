module

public import NHBandPoisson.CrossoverCenterPositiveHermitianLinear
public import NHBandPoisson.CrossoverEdgeTraceLogGauge
public import NHBandPoisson.CrossoverCyclicPrimitive
public import NHBandPoisson.GinibreShiftedBlockProduct

/-! The skew part of a closed spatial tangent is the first variation
of a sitewise similarity of the flat center operator. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)

def crossoverCenterSpatialEdgeDiagonal (U : J→M) : G :=
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ U i ⊗ₖ (1:M))

set_option maxHeartbeats 6500000 in
theorem crossoverCenterFlat_shifted (hl : 3≤l+1) :
    ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P) =
      ginibreShiftedBlockPerturbation true true 0 (fun _ ↦ (1:P))+
      ginibreShiftedBlockPerturbation false false 0 (fun _ ↦ (4/9:ℂ) • (1:P))+
      ginibreShiftedBlockPerturbation false false 1 (fun _ ↦ (1/9:ℂ) • (1:P))+
      ginibreShiftedBlockPerturbation false false (-1) (fun _ ↦ (1/9:ℂ) • (1:P)) := by
  rw [← sum_flat_crossoverCenterPhysicalTensorTerms hl (fun _ ↦ (0:HermitianMatrixCoordinates (k+1))) (fun _ ↦ 0)]
  have hD : ginibreShiftedBlockPerturbation false false (0:J) (fun _ ↦ (2/9:ℂ) • (1:P))+
      ginibreShiftedBlockPerturbation false false 0 (fun _ ↦ (2/9:ℂ) • (1:P))=
      ginibreShiftedBlockPerturbation false false 0 (fun _ ↦ (4/9:ℂ) • (1:P)) := by
    rw [← crossoverCenterShiftedTensor_add]
    congr 1
    funext i
    rw [← add_smul]
    norm_num
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,crossoverCenterPhysicalTensorTerms,
    GinibreShiftedTensorTerm.flat,GinibreShiftedTensorTerm.flatTensor,GinibreShiftedTensorTerm.embed,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.smul_kronecker,Matrix.one_kronecker_one,one_smul,add_zero]
  rw [← hD]
  abel

private theorem center_kronecker_sub_left (U V W : M) : (U-V) ⊗ₖ W=U ⊗ₖ W-V ⊗ₖ W := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]

private theorem center_kronecker_sub_right {I : Type*} (U : Matrix I I ℂ) (V W : P) :
    U ⊗ₖ (V-W)=U ⊗ₖ V-U ⊗ₖ W := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]

private theorem center_shifted_sub (a b : Bool) (d : J) (U V : J→P) :
    ginibreShiftedBlockPerturbation a b d (fun i ↦ U i-V i)=
      ginibreShiftedBlockPerturbation a b d U-ginibreShiftedBlockPerturbation a b d V := by
  simp only [ginibreShiftedBlockPerturbation,center_kronecker_sub_right,Finset.sum_sub_distrib]

set_option maxHeartbeats 13000000 in
theorem crossoverCenterPositiveSkewLinear_eq_gauge (hl : 3≤l+1) (U S : J→M)
    (hU : ∀ i,U (next i)-U i=(1/2:ℂ) • S i) :
    crossoverCenterPositiveSkewLinear S=crossoverEdgeLinearGauge (ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P))
      (crossoverCenterSpatialEdgeDiagonal U) := by
  have hNext (i : J) : i+1=next i := (finRotate_apply i).symm
  have hPrev (i : J) : i+ -1=prev i := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  have hD₁ (i : J) : (1/9:ℂ) • (U (i+1) ⊗ₖ (1:M))-(1/9:ℂ) • (U i ⊗ₖ (1:M))=
      ((1/18:ℂ) • S i) ⊗ₖ (1:M) := by
    rw [hNext,← smul_sub,← center_kronecker_sub_left,hU,← Matrix.smul_kronecker,smul_smul]
    norm_num
  have hD₂ (i : J) : (1/9:ℂ) • (U (i+ -1) ⊗ₖ (1:M))-(1/9:ℂ) • (U i ⊗ₖ (1:M))=
      ((-(1/18):ℂ) • S (prev i)) ⊗ₖ (1:M) := by
    have h := hU (prev i)
    rw [Equiv.apply_symm_apply] at h
    rw [hPrev,← smul_sub,← center_kronecker_sub_left,show U (prev i)-U i=-(U i-U (prev i)) by abel,
      h,← Matrix.smul_kronecker,smul_neg,smul_smul,← neg_smul]
    norm_num
  unfold crossoverEdgeLinearGauge crossoverCenterSpatialEdgeDiagonal crossoverCenterPositiveSkewLinear
  rw [crossoverCenterFlat_shifted hl]
  simp only [Matrix.add_mul,Matrix.mul_add,ginibreShiftedBlockPerturbation_mul,Bool.true_eq_false,
    Bool.false_eq_true,ite_false,ite_true,zero_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,add_zero,zero_add]
  have hCombine :
      (ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (4/9:ℂ) • (U i ⊗ₖ (1:M)))+
       ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (1/9:ℂ) • (U (i+1) ⊗ₖ (1:M)))+
       ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ (1/9:ℂ) • (U (i+ -1) ⊗ₖ (1:M))))-
      (ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (4/9:ℂ) • (U i ⊗ₖ (1:M)))+
       ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (1/9:ℂ) • (U i ⊗ₖ (1:M)))+
       ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ (1/9:ℂ) • (U i ⊗ₖ (1:M))))=
      (ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (1/9:ℂ) • (U (i+1) ⊗ₖ (1:M)))-
       ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (1/9:ℂ) • (U i ⊗ₖ (1:M))))+
      (ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ (1/9:ℂ) • (U (i+ -1) ⊗ₖ (1:M)))-
       ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ (1/9:ℂ) • (U i ⊗ₖ (1:M)))) := by abel
  rw [hCombine,← center_shifted_sub,← center_shifted_sub]
  simp only [hD₁,hD₂]

theorem exists_crossoverCenterPositiveSkewLinear_eq_gauge (hl : 3≤l+1)
    (S : J→M) (hS : ∑ i,S i=0) :
    ∃ P₀ : G, crossoverCenterPositiveSkewLinear S=
      crossoverEdgeLinearGauge (ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)) P₀ := by
  let U := crossoverCyclicPrimitive (fun i ↦ (1/2:ℂ) • S i)
  refine ⟨crossoverCenterSpatialEdgeDiagonal U,crossoverCenterPositiveSkewLinear_eq_gauge hl U S ?_⟩
  apply crossoverCyclicPrimitive_difference
  rw [← Finset.smul_sum,hS,smul_zero]

end NHBandPoisson
