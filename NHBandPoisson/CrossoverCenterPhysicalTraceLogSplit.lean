module

public import NHBandPoisson.CrossoverCenterPhysicalSignedDeterminant

/-! The center quadratic trace-log splits exactly into the pure
positive and compact terms and the mixed contraction. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)

def crossoverCenterPositivePhysicalSecond (x : J→X) : G :=
  let Q (i : J) := crossoverCenterPhysicalPositiveLocalQuadratic (x (prev i)) (x i)
  crossoverCenterSpatialEdgePerturbation (fun i ↦ (Q i).toBlocks₁₁) (fun i ↦ (Q i).toBlocks₁₂)
    (fun i ↦ (Q i).toBlocks₂₁) (fun i ↦ (Q i).toBlocks₂₂)

def crossoverCenterMixedPhysicalSecond (x : J→X) (Y : J→M) : G :=
  let L (i : J) := crossoverCenterPhysicalPositiveLocalLinear (x (prev i)) (x i)
  let Z (i : J) := (-Complex.I) • Y i
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (L (next i)).toBlocks₁₁ ⊗ₖ Z i)+
  ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (L (next i)).toBlocks₁₂ ⊗ₖ Z i)

private theorem centerPhysicalTensorRightQuadratic_phase (Y : M) :
    (1/2:ℂ) • ((-Complex.I) • Y)^2=(-(1/2):ℂ) • Y^2 := by
  simp only [pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I]
  congr 1
  ring

set_option maxHeartbeats 12500000 in
theorem sum_quadratic_crossoverCenterPhysicalTensorTerms (x : J→X) (Y : J→M) :
    (∑ j,(crossoverCenterPhysicalTensorTerms x Y j).quadratic (crossoverCenterPhysicalTensorLeftQuadratic x j)
        (crossoverCenterPhysicalTensorRightQuadratic Y j))=
      crossoverCenterPositivePhysicalSecond x+
        crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)+
        crossoverCenterMixedPhysicalSecond x Y := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,crossoverCenterPhysicalTensorTerms,
    crossoverCenterPhysicalTensorLeftQuadratic,crossoverCenterPhysicalTensorRightQuadratic,
    GinibreShiftedTensorTerm.quadratic,GinibreShiftedTensorTerm.embed,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  unfold GinibreShiftedTensorTerm.quadraticTensor
  simp only [Matrix.zero_kronecker,Matrix.kronecker_zero,add_zero,one_smul,zero_add,
    Matrix.smul_kronecker,crossoverCenterPositivePhysicalSecond,crossoverCenterSpatialEdgePerturbation,
    crossoverCenterAngularEdgePerturbation,crossoverCenterMixedPhysicalSecond,centerPhysicalTensorRightQuadratic_phase]
  simp_rw [Matrix.add_kronecker,crossoverCenterShiftedTensor_add]
  have hZero (s t : Bool) (d : J) : ginibreShiftedBlockPerturbation s t d (fun _ ↦ (0:P))=0 := by
    simp [ginibreShiftedBlockPerturbation]
  simp only [hZero,zero_add]
  abel

private theorem crossoverEdgeTraceLogCoefficient_add_pair {I : Type*} [Fintype I] [DecidableEq I]
    (A B C Q R S : Matrix I I ℂ) :
    crossoverEdgeTraceLogCoefficient A (B+C) (Q+R+S)=
      crossoverEdgeTraceLogCoefficient A B Q+crossoverEdgeTraceLogCoefficient A C R+
        ((A⁻¹*S).trace-((A⁻¹*B)*(A⁻¹*C)).trace) := by
  simp only [crossoverEdgeTraceLogCoefficient,pow_two,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  rw [Matrix.trace_mul_comm (A⁻¹*C) (A⁻¹*B)]
  ring

theorem crossoverCenterPhysicalTraceLogQuadratic_split (x : J→X) (Y : J→M) :
    let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    let B := crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)
    let C := crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)
    crossoverCenterPhysicalTraceLogQuadratic x Y =
      crossoverEdgeTraceLogCoefficient A B (crossoverCenterPositivePhysicalSecond x)+
      crossoverCenterAngularQuadraticCoefficient Y+
      ((A⁻¹*crossoverCenterMixedPhysicalSecond x Y).trace-((A⁻¹*B)*(A⁻¹*C)).trace) := by
  intro A B C
  unfold crossoverCenterPhysicalTraceLogQuadratic
  dsimp only
  rw [sum_linear_crossoverCenterPhysicalTensorTerms,sum_quadratic_crossoverCenterPhysicalTensorTerms,
    crossoverEdgeTraceLogCoefficient_add_pair]
  rfl

end NHBandPoisson
