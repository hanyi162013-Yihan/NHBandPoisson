module

public import NHBandPoisson.CrossoverCenterHermitianHeightTraceLog
public import NHBandPoisson.CrossoverCenterShiftedPositiveGauge

/-! The periodic positive height Hessian depends only on the
Hermitian part of the first site height. -/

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
local notation "B" => Matrix (F⊕F) (F⊕F) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)
local notation "K" => ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)

private def heightGaugeSecond (S T U : J→M) (i : J) : M :=
  T i+S i*U i+(1/2:ℂ) • (U i)^2

private theorem relativeHeightLinear_add (S U : J→M) (i j : J) :
    crossoverCenterRelativeHeightLinear (S+U) i j =
      crossoverCenterRelativeGaugeLinear (crossoverCenterRelativeHeightLinear S i j) (U i) (U j) := by
  simp only [crossoverCenterRelativeHeightLinear,crossoverCenterRelativeGaugeLinear,Pi.add_apply]
  abel

set_option maxHeartbeats 7000000 in
private theorem relativeHeightQuadratic_gauge (S T U : J→M) (i j : J) :
    crossoverCenterRelativeHeightQuadratic (S+U) (heightGaugeSecond S T U) i j =
      crossoverCenterRelativeGaugeQuadratic (crossoverCenterRelativeHeightLinear S i j)
        (crossoverCenterRelativeHeightQuadratic S T i j) (U i) (U j) := by
  simp only [crossoverCenterRelativeHeightQuadratic,crossoverCenterRelativeHeightLinear,
    crossoverCenterRelativeGaugeQuadratic,heightGaugeSecond,Pi.add_apply,pow_two,sub_eq_add_neg,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,neg_add_rev,neg_neg]
  module

private def positiveHeightLocalLinear (S : J→M) (i : J) : B :=
  crossoverCenterPositiveCovarianceLinear (crossoverCenterRelativeHeightLinear S i (prev i))
    (crossoverCenterRelativeHeightLinear S i (next i))

private theorem positiveHeightLocalLinear_assembly (S : J→M) :
    crossoverCenterSpatialCovariancePerturbation (positiveHeightLocalLinear S) =
      crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement S) := by
  simp only [positiveHeightLocalLinear,crossoverCenterRelativeHeightLinear,crossoverCenterPositiveHeightIncrement,
    crossoverCenterPositiveMatrixLinear,crossoverCenterPositiveCovarianceLinear,
    crossoverCenterSpatialCovariancePerturbation,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,Equiv.apply_symm_apply,neg_sub,neg_smul]

private theorem crossoverCenterBlockGaugeQuadratic_diag (c : ℂ) (L U : M) :
    crossoverCenterBlockGaugeQuadratic c L U U=L*U-U*L := by
  have h : (1/2:ℂ) • U^2-U*U+(1/2:ℂ) • U^2=0 := by
    rw [pow_two]
    module
  simp only [crossoverCenterBlockGaugeQuadratic,h,smul_zero,add_zero]

set_option maxHeartbeats 13000000 in
private theorem positiveHeightLinear_gauge (hl : 3≤l+1) (S U : J→M) (hU : ∀ i,(U i)ᴴ= -U i) :
    crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement (S+U)) =
      crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement S)+
        crossoverEdgeLinearGauge K (crossoverCenterSpatialEdgeDiagonal U) := by
  let X i := (2:ℂ) • (U (next i)-U i)
  let E (i : J) := Matrix.fromBlocks (0:M) ((1/9:ℂ) • (U i-U (prev i)))
    ((1/9:ℂ) • (U (prev i)-U i)) 0
  have hLoc : positiveHeightLocalLinear (S+U)=positiveHeightLocalLinear S+E := by
    funext i
    simp only [positiveHeightLocalLinear,relativeHeightLinear_add]
    exact crossoverCenterPositiveCovarianceLinear_gauge _ _ _ _ _ (hU i) (hU (prev i)) (hU (next i))
  have hX (i : J) : U (next i)-U i=(1/2:ℂ) • X i := by
    simp only [X,smul_smul]
    norm_num
  have hE : crossoverCenterSpatialCovariancePerturbation E=crossoverCenterPositiveSkewLinear X := by
    simp only [E,X,crossoverCenterSpatialCovariancePerturbation,crossoverCenterSpatialEdgePerturbation,
      Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂,crossoverCenterPositiveSkewLinear,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply,add_zero,Matrix.zero_kronecker,smul_smul]
    have hZero : ginibreShiftedBlockPerturbation false false (0:J) (fun _ ↦ (0:P))=0 := by
      simp [ginibreShiftedBlockPerturbation]
    rw [hZero,zero_add]
    rw [show (1/18:ℂ)*2=1/9 by norm_num,show (-(1/18):ℂ)*2= -(1/9) by norm_num]
    simp only [neg_smul,← smul_neg,neg_sub]
  rw [← positiveHeightLocalLinear_assembly (S+U),hLoc,crossoverCenterSpatialCovariancePerturbation_add,
    positiveHeightLocalLinear_assembly,hE,crossoverCenterPositiveSkewLinear_eq_gauge hl U X hX]

set_option maxHeartbeats 15000000 in
private theorem positiveHeightQuadratic_gauge (hl : 3≤l+1) (S T U : J→M)
    (hU : ∀ i,(U i)ᴴ= -U i) :
    let A := crossoverCenterSpatialCovariancePerturbation
      (crossoverCenterPositiveHeightCovarianceQuadratic S T)
    let L := crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement S)
    crossoverCenterSpatialCovariancePerturbation
        (crossoverCenterPositiveHeightCovarianceQuadratic (S+U) (heightGaugeSecond S T U)) =
      A+crossoverEdgeQuadraticGauge K L (crossoverCenterSpatialEdgeDiagonal U) := by
  intro A L
  let Z := positiveHeightLocalLinear S
  let E (i : J) := Matrix.fromBlocks
    (crossoverCenterBlockGaugeQuadratic (2/9) (Z i).toBlocks₁₁ (U (prev i)) (U (prev i)))
    (crossoverCenterBlockGaugeQuadratic (1/9) (Z i).toBlocks₁₂ (U (prev i)) (U i))
    (crossoverCenterBlockGaugeQuadratic (1/9) (Z i).toBlocks₂₁ (U i) (U (prev i)))
    (crossoverCenterBlockGaugeQuadratic (2/9) (Z i).toBlocks₂₂ (U i) (U i))
  have hLoc : crossoverCenterPositiveHeightCovarianceQuadratic (S+U) (heightGaugeSecond S T U) =
      crossoverCenterPositiveHeightCovarianceQuadratic S T+E := by
    funext i
    simp only [crossoverCenterPositiveHeightCovarianceQuadratic,relativeHeightLinear_add,relativeHeightQuadratic_gauge]
    exact crossoverCenterPositiveCovarianceQuadratic_gauge _ _ _ _ _ _ _ (hU i) (hU (prev i)) (hU (next i))
  have hA : L=crossoverCenterSpatialShift 0 (fun i ↦ (Z (next i)).toBlocks₁₁+(Z i).toBlocks₂₂)+
      crossoverCenterSpatialShift 1 (fun i ↦ (Z (next i)).toBlocks₁₂)+
      crossoverCenterSpatialShift (-1) (fun i ↦ (Z i).toBlocks₂₁) := by
    rw [show L=crossoverCenterPositiveMatrixLinear (crossoverCenterPositiveHeightIncrement S) from rfl,
      ← positiveHeightLocalLinear_assembly S]
    rfl
  have h₀ (i : J) :
      crossoverCenterBlockGaugeQuadratic (2/9) (Z (next i)).toBlocks₁₁ (U i) (U i)+
        crossoverCenterBlockGaugeQuadratic (2/9) (Z i).toBlocks₂₂ (U i) (U i)=
      crossoverCenterBlockGaugeQuadratic (4/9) ((Z (next i)).toBlocks₁₁+(Z i).toBlocks₂₂) (U i) (U i) := by
    simp only [crossoverCenterBlockGaugeQuadratic_diag,Matrix.add_mul,Matrix.mul_add]
    abel
  have hNext (i : J) : i+1=next i := (finRotate_apply i).symm
  have hPrev (i : J) : i+ -1=prev i := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  rw [hLoc,crossoverCenterSpatialCovariancePerturbation_add,hA,crossoverEdgeQuadraticGauge_centerSpatial hl]
  simp only [A,crossoverCenterSpatialCovariancePerturbation,crossoverCenterSpatialEdgePerturbation,
    crossoverCenterSpatialShift_apply,E,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,Equiv.symm_apply_apply,h₀,hNext,hPrev]

theorem crossoverCenterPositiveHeightTraceLog_gauge (hl : 3≤l+1) (S T U : J→M)
    (hU : ∀ i,(U i)ᴴ= -U i) :
    crossoverCenterPositiveHeightTraceLog (S+U) T=crossoverCenterPositiveHeightTraceLog S T := by
  rw [crossoverCenterPositiveHeightTraceLog_independent (S+U) T (heightGaugeSecond S T U)]
  unfold crossoverCenterPositiveHeightTraceLog
  rw [positiveHeightLinear_gauge hl S U hU,positiveHeightQuadratic_gauge hl S T U hU]
  have h₀ := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  exact crossoverEdgeTraceLogCoefficient_gauge _ _ _ _ (ginibreKronecker_one_det_inv _ h₀).1

theorem crossoverCenterPositiveHeightTraceLog_hermitian (hl : 3≤l+1) (S T : J→M) :
    crossoverCenterPositiveHeightTraceLog S T =
      crossoverCenterPositiveHeightTraceLog (crossoverCenterHermitianPart ∘ S) T := by
  let U (i : J) := crossoverCenterHermitianPart (S i)-S i
  have hH (X : M) : (crossoverCenterHermitianPart X)ᴴ=crossoverCenterHermitianPart X := by
    have h : star (1/2:ℂ)=1/2 := by
      rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
    simp only [crossoverCenterHermitianPart,Matrix.conjTranspose_smul,h,Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose,add_comm]
  have hU (i : J) : (U i)ᴴ= -U i := by
    change (crossoverCenterHermitianPart (S i)-S i)ᴴ= -(crossoverCenterHermitianPart (S i)-S i)
    rw [Matrix.conjTranspose_sub,hH,neg_sub]
    simp only [crossoverCenterHermitianPart,smul_add]
    module
  have hSU : S+U=crossoverCenterHermitianPart ∘ S := by
    funext i
    simp only [U,Pi.add_apply,Function.comp_apply]
    abel
  rw [← hSU,crossoverCenterPositiveHeightTraceLog_gauge hl S T U hU]

end NHBandPoisson
