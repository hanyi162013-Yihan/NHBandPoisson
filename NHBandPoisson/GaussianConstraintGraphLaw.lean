module

public import NHBandPoisson.GaussianConstraintGraphPrecision
public import NHBandPoisson.GaussianProperComplexRegression

/-! The free conditioned Gaussian, mapped through the closing graph,
is the full Gaussian regression residual. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]

theorem gaussianConstraintGraphEmbedding_residual
    (S : Matrix (F⊕J) (F⊕J) ℂ) (A : Matrix J (F⊕J) ℂ)
    (hA : IsUnit A.toCols₂.det) (hQ : IsUnit (gaussianConstraintCovariance S A).det) :
    let T := gaussianConstraintGraphEmbedding A
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    T*B*P=P := by
  intro T B P
  have hAP : A*P=0 := mul_gaussianConstraintResidual S A hQ
  ext i j
  let col (l : F⊕J) := P l j
  have hCol : A *ᵥ col=0 := funext fun a ↦ congrFun (congrFun hAP a) j
  have h := congrFun (gaussianConstraintGraphEmbedding_mulVec_of_closed A hA col hCol) i
  change (T *ᵥ (B *ᵥ col)) i=P i j at h
  rw [mulVec_mulVec] at h
  exact h

theorem map_gaussianProperComplex_freeConstraintGraph
    (S : Matrix (F⊕J) (F⊕J) ℂ) (hS : S.PosSemidef)
    (A : Matrix J (F⊕J) ℂ) (hA : IsUnit A.toCols₂.det)
    (hQ : IsUnit (gaussianConstraintCovariance S A).det) :
    let T := gaussianConstraintGraphEmbedding A
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    (gaussianProperComplex (B*(P*S*Pᴴ)*Bᴴ)).map
      (gaussianMatrixReadout (gaussianComplexMatrixRealification T))=
      gaussianProperComplex (P*S*Pᴴ) := by
  intro T B P
  have hC := (gaussianConstraintResidual_covariance_posSemidef hS A).mul_mul_conjTranspose_same B
  have hTBP : T*B*P=P := gaussianConstraintGraphEmbedding_residual S A hA hQ
  rw [gaussianProperComplex_map_matrix hC]
  congr 1
  change T*(B*(P*S*Pᴴ)*Bᴴ)*Tᴴ=P*S*Pᴴ
  have hAdj : Pᴴ*Bᴴ*Tᴴ=Pᴴ := by
    rw [← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,← Matrix.mul_assoc T B P,hTBP]
  calc
    _ = (T*B*P)*S*(Pᴴ*Bᴴ*Tᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hTBP,hAdj]

end NHBandPoisson
