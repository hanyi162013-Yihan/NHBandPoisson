module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveJets
public import NHBandPoisson.GinibreRingDeterminantTerms
public import NHBandPoisson.CrossoverCenterAngularEdge

/-! At the center there are five tensor contributions: the identity
site block and the four local positive covariance blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)
local notation "Term" => GinibreShiftedTensorTerm l F F

def crossoverCenterPhysicalBackward (x : J→X) (i : J) : M := (ginibreFrameTriangular (x (prev i)))⁻¹

def crossoverCenterPhysicalForward (x : J→X) (i : J) : M := ginibreFrameTriangular (x i)

def crossoverCenterPhysicalAngular (Y : J→M) (i : J) : M := ginibreMatrixExponential ((-Complex.I) • Y i)

def crossoverCenterPhysicalTensorTerms (x : J→X) (Y : J→M) : Fin 5→Term :=
  let K (i : J) := ginibreLocalSpecialEdgeCovariance (crossoverCenterPhysicalBackward x i)
    (crossoverCenterPhysicalForward x i)
  let L (i : J) := crossoverCenterPhysicalPositiveLocalLinear (x (prev i)) (x i)
  let V := crossoverCenterPhysicalAngular Y
  let Z (i : J) := (-Complex.I) • Y i
  let u (_ : J) : M := 1
  let z (_ : J) : M := 0
  ![
    ⟨true,true,0,1,u,u,1,1,z,z⟩,
    ⟨false,false,0,1,(fun i ↦ (K (next i)).toBlocks₁₁),V,(2/9:ℂ) • 1,1,
      (fun i ↦ (L (next i)).toBlocks₁₁),Z⟩,
    ⟨false,false,0,1,(fun i ↦ (K i).toBlocks₂₂),u,(2/9:ℂ) • 1,1,
      (fun i ↦ (L i).toBlocks₂₂),z⟩,
    ⟨false,false,1,1,(fun i ↦ (K (next i)).toBlocks₁₂),V,(1/9:ℂ) • 1,1,
      (fun i ↦ (L (next i)).toBlocks₁₂),Z⟩,
    ⟨false,false,-1,1,(fun i ↦ (K i).toBlocks₂₁),u,(1/9:ℂ) • 1,1,
      (fun i ↦ (L i).toBlocks₂₁),z⟩]

def crossoverCenterPhysicalTensorLeftQuadratic (x : J→X) : Fin 5→J→M :=
  let Q (i : J) := crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i)
  ![fun _ ↦ 0, fun i ↦ (Q (next i)).toBlocks₁₁,fun i ↦ (Q i).toBlocks₂₂,
    fun i ↦ (Q (next i)).toBlocks₁₂,fun i ↦ (Q i).toBlocks₂₁]

def crossoverCenterPhysicalTensorRightQuadratic (Y : J→M) : Fin 5→J→M :=
  let Q (i : J) : M := (1/2:ℂ) • ((-Complex.I) • Y i)^2
  ![fun _ ↦ 0,Q,fun _ ↦ 0,Q,fun _ ↦ 0]

private theorem shifted_tensor_zero (s t : Bool) (d : J) :
    ginibreShiftedBlockPerturbation s t d (fun _ ↦ (0:P))=0 := by
  simp [ginibreShiftedBlockPerturbation]

theorem crossoverCenterPhysicalTensorTerms_offset (x : J→X) (Y : J→M) (c : Fin 5) :
    let d := (crossoverCenterPhysicalTensorTerms x Y c).offset
    d=0 ∨ d=1 ∨ d= -1 := by
  fin_cases c <;> simp [crossoverCenterPhysicalTensorTerms]

set_option maxHeartbeats 7000000 in
theorem sum_actual_crossoverCenterPhysicalTensorTerms (hl : 3≤l+1) (x : J→X) (Y : J→M) :
    let T := crossoverCenterPhysicalTensorTerms x Y
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    (∑ c, (T c).actual)=
      (crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
        (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0).submatrix e e := by
  intro T e
  rw [crossoverLocalGaugedAugmented_eq_shiftedFactors hl]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,T,crossoverCenterPhysicalTensorTerms,ginibreRingShiftedFactors,GinibreShiftedTensorTerm.actual,
    GinibreShiftedTensorTerm.embed,Matrix.cons_val_zero,Matrix.cons_val_succ,star_zero,
    neg_zero,zero_smul,one_smul,shifted_tensor_zero,add_zero]
  unfold GinibreShiftedTensorTerm.tensor
  simp only [one_smul]
  abel

set_option maxHeartbeats 6500000 in
theorem sum_flat_crossoverCenterPhysicalTensorTerms (hl : 3≤l+1) (x : J→X) (Y : J→M) :
    (∑ c,(crossoverCenterPhysicalTensorTerms x Y c).flat)=ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P) := by
  let E := ginibreSpecialFlatBlocks (k+1)
  let T := ginibreRingScalarDeterminantTerms (l:=l) 0 (fun _ ↦ (1:M)) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ E) (fun _ ↦ E)
  have h := sum_flat_ginibreRingScalarDeterminantTerms (k:=k+1) hl 0 (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ E) (fun _ ↦ E)
  change (∑ c,(T c).flat)=_ at h
  rw [← h]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,T,E,crossoverCenterPhysicalTensorTerms,ginibreRingScalarDeterminantTerms,
    GinibreShiftedTensorTerm.flat,GinibreShiftedTensorTerm.flatTensor,GinibreShiftedTensorTerm.embed,
    Matrix.cons_val_zero,Matrix.cons_val_succ,ginibreSpecialFlatBlocks,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
    Complex.ofReal_one,star_zero,neg_zero,zero_smul,one_smul,shifted_tensor_zero,add_zero]
  abel

theorem crossoverCenterShiftedTensor_add (s t : Bool) (d : J) (U V : J→P) :
    ginibreShiftedBlockPerturbation s t d (fun i ↦ U i+V i)=
      ginibreShiftedBlockPerturbation s t d U+ginibreShiftedBlockPerturbation s t d V := by
  simp only [ginibreShiftedBlockPerturbation,Matrix.kronecker_add,Finset.sum_add_distrib]

set_option maxHeartbeats 11500000 in
theorem sum_linear_crossoverCenterPhysicalTensorTerms (x : J→X) (Y : J→M) :
    (∑ j,(crossoverCenterPhysicalTensorTerms x Y j).linear)=
      crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)+
        crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,crossoverCenterPhysicalTensorTerms,
    GinibreShiftedTensorTerm.linear,GinibreShiftedTensorTerm.embed,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  unfold GinibreShiftedTensorTerm.linearTensor
  simp only [Matrix.zero_kronecker,Matrix.kronecker_zero,add_zero,one_smul,shifted_tensor_zero,zero_add,
    Matrix.smul_kronecker,crossoverCenterPositiveMatrixLinear,crossoverCenterSpatialEdgePerturbation,
    crossoverCenterAngularEdgePerturbation,Function.comp_apply,crossoverCenterPhysicalPositiveLocalLinear,
    crossoverCenterPositiveCovarianceLinear,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,neg_smul]
  simp_rw [Matrix.add_kronecker,crossoverCenterShiftedTensor_add]
  abel

end NHBandPoisson
