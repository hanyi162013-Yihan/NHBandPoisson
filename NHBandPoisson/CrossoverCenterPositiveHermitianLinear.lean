module

public import NHBandPoisson.CrossoverCenterPositiveHeightHessian

/-! The lower-triangular positive tangent consists of the mass tangent
and a skew variation on the two oriented edge offsets. -/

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

def crossoverCenterHermitianPart (X : M) : M := (1/2:ℂ) • (X+Xᴴ)

def crossoverCenterSkewPart (X : M) : M := X-Xᴴ

set_option maxHeartbeats 9000000 in
theorem crossoverCenterPositiveCovarianceLinear_hermitian_skew (p x : M) :
    crossoverCenterPositiveCovarianceLinear (-p) x =
      crossoverCenterPositiveCovarianceLinear (-crossoverCenterHermitianPart p) (crossoverCenterHermitianPart x)+
      Matrix.fromBlocks (0:M) ((1/18:ℂ) • crossoverCenterSkewPart p)
        ((-(1/18):ℂ) • crossoverCenterSkewPart p) 0 := by
  have hc : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  unfold crossoverCenterPositiveCovarianceLinear crossoverCenterHermitianPart crossoverCenterSkewPart
  dsimp only
  rw [Matrix.fromBlocks_add]
  congr 1 <;> simp only [Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,hc,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
    smul_add,smul_smul,smul_neg,neg_smul,add_zero,sub_eq_add_neg]
  all_goals module

def crossoverCenterPositiveSkewLinear (S : J→M) : G :=
  ginibreShiftedBlockPerturbation false false 1 (fun i ↦ ((1/18:ℂ) • S i) ⊗ₖ (1:M))+
  ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ ((-(1/18):ℂ) • S (prev i)) ⊗ₖ (1:M))

set_option maxHeartbeats 10500000 in
theorem crossoverCenterPositiveMatrixLinear_hermitian_skew (X : J→M) :
    crossoverCenterPositiveMatrixLinear X=
      crossoverCenterPositiveMatrixLinear (crossoverCenterHermitianPart ∘ X)+
        crossoverCenterPositiveSkewLinear (crossoverCenterSkewPart ∘ X) := by
  let L (X : J→M) (i : J) := crossoverCenterPositiveCovarianceLinear (-X (prev i)) (X i)
  let S (i : J) := crossoverCenterSkewPart (X (prev i))
  let Z (i : J) := Matrix.fromBlocks (0:M) ((1/18:ℂ) • S i) ((-(1/18):ℂ) • S i) 0
  have hEq (U : J→M) : crossoverCenterPositiveMatrixLinear U=crossoverCenterSpatialCovariancePerturbation (L U) := by
    simp only [L,crossoverCenterPositiveMatrixLinear,crossoverCenterSpatialCovariancePerturbation,
      crossoverCenterPositiveCovarianceLinear,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,neg_smul]
  have hL : L X=L (crossoverCenterHermitianPart ∘ X)+Z := by
    funext i
    exact crossoverCenterPositiveCovarianceLinear_hermitian_skew (X (prev i)) (X i)
  rw [hEq X,hEq (crossoverCenterHermitianPart ∘ X),hL,crossoverCenterSpatialCovariancePerturbation_add]
  simp only [Z,S,crossoverCenterSpatialCovariancePerturbation,crossoverCenterSpatialEdgePerturbation,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    zero_add,Matrix.zero_kronecker,Equiv.symm_apply_apply,crossoverCenterPositiveSkewLinear,Function.comp_apply]
  have hZero : ginibreShiftedBlockPerturbation false false (0:J) (fun _ ↦ (0:P))=0 := by
    simp [ginibreShiftedBlockPerturbation]
  rw [hZero,zero_add]

end NHBandPoisson
