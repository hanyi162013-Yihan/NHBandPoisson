module

public import NHBandPoisson.CrossoverCyclicShearRowCovariance
public import NHBandPoisson.CrossoverConditionedShearCoupling

/-! The finite conditional Schur graph and terminal Gaussian path
projection have the same shear law in site coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n k : ℕ}

local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n×I
local notation "M" => Matrix I I ℂ
local notation "X" => Fin n→HermitianMatrixCoordinates k
local notation "D" => EuclideanSpace ℝ (J×(I×Fin 2))
local notation "V" => C(unitInterval,EuclideanSpace ℝ (I×Fin 2))

private theorem gaussianConstraintResidual_reindex
    (K : Matrix J J ℂ) (a : Fin n→ℝ) (x : X) :
    let e := ginibreFrameGaussianRowIndex n k
    let S := K ⊗ₖ (1:M)
    let A := ginibreRowConstraintMatrix (ginibreFrameClosingRowWeight a x)
    gaussianConstraintResidual (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)=(gaussianConstraintResidual S A).submatrix e e := by
  intro e S A
  let C := (gaussianConstraintCovariance S A)⁻¹
  have hR : gaussianConstraintRegression (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)=(gaussianConstraintRegression S A).submatrix e id := by
    unfold gaussianConstraintRegression
    rw [gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
    change S.submatrix e e * (A.submatrix id e)ᴴ * C=(S*Aᴴ*C).submatrix e id
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    exact Matrix.submatrix_mul_equiv (S*Aᴴ) C e (Equiv.refl _) id
  unfold gaussianConstraintResidual
  rw [hR]
  change 1-(gaussianConstraintRegression S A).submatrix e id*A.submatrix id e=
    ((1:Matrix (J×I) (J×I) ℂ)-gaussianConstraintRegression S A*A).submatrix e e
  have hMul : (gaussianConstraintRegression S A).submatrix e id*A.submatrix id e=
      (gaussianConstraintRegression S A*A).submatrix e e :=
    Matrix.submatrix_mul_equiv (gaussianConstraintRegression S A) A e (Equiv.refl _) e
  have hOne := Matrix.submatrix_one_equiv (α:=ℂ) e
  rw [← hOne,hMul]
  rfl

set_option maxHeartbeats 6400000 in
theorem map_ginibreFrameFullConditionedRowSiteReadout_eq_residual
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n→ℝ) (x : X) :
    let E := ginibreFrameClosingRowWeight a x
    let S := K ⊗ₖ (1:M)
    let P := gaussianConstraintResidual S (ginibreRowConstraintMatrix E)
    let e := (Equiv.prodAssoc J I (Fin 2)).symm
    (ginibreFrameConditionedRowKernel K hK (a,x)).map (ginibreFrameFullConditionedRowSiteReadout a x)=
      (gaussianProperComplex (P*S*Pᴴ)).map (euclideanCoordinateReadout e) := by
  intro E S P e
  let r := ginibreFrameGaussianRowIndex n k
  let f := ginibreFrameFullConditionedRowSiteIndex n k
  let S' := ginibreFrameReindexedRowCovariance (k:=k) K
  let A' := ginibreFrameClosingGaussianConstraint a x
  let P' := gaussianConstraintResidual S' A'
  have hP : P'=P.submatrix r r := gaussianConstraintResidual_reindex K a x
  have hS : S'=S.submatrix r r := rfl
  have hRes : P'*S'*P'ᴴ=(P*S*Pᴴ).submatrix r r := by
    rw [hP,hS,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have hRead := map_ginibreFrameFullConditionedRowReadout K hK a x
  change (ginibreFrameConditionedRowKernel K hK (a,x)).map (ginibreFrameFullConditionedRowReadout a x)=
    gaussianProperComplex (P'*S'*P'ᴴ) at hRead
  change (ginibreFrameConditionedRowKernel K hK (a,x)).map
    (euclideanCoordinateReadout f ∘ ginibreFrameFullConditionedRowReadout a x)=_
  rw [← Measure.map_map (euclideanCoordinateReadout f).continuous.measurable
    (measurable_ginibreFrameFullConditionedRowReadout a x),hRead,hRes]
  let B := gaussianProperComplexRealCovariance (P*S*Pᴴ)
  let g := Equiv.prodCongr r (Equiv.refl (Fin 2))
  have hB : B.PosSemidef := posSemidef_gaussianProperComplexRealCovariance
    (gaussianConstraintResidual_covariance_posSemidef (hK.kronecker Matrix.PosDef.one).posSemidef _)
  change (multivariateGaussian 0 (B.submatrix g g)).map (euclideanCoordinateReadout f)=
    (multivariateGaussian 0 B).map (euclideanCoordinateReadout e)
  rw [(measurePreserving_euclideanCoordinateReadout_multivariateGaussian f 0 (hB.submatrix g)).map_eq,
    (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0 hB).map_eq]
  congr 1
  ext i j
  change B (g (f i)) (g (f j))=B (e i) (e j)
  have h (i : J×(I×Fin 2)) : g (f i)=e i := by
    rcases i with ⟨i,b,c⟩
    change (r (r.symm (i,b)),c)=((i,b),c)
    rw [Equiv.apply_symm_apply]
  rw [h,h]

set_option maxHeartbeats 5800000 in
theorem crossoverFrameConditionedShearPathLaw_eq_terminalProjection
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n→ℝ) (x : X) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let E := ginibreFrameClosingRowWeight a x
    let U := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    let C := crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K E)
    let R := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C)
    let ν := multivariateGaussian (0:D) (crossoverCyclicProperComplexDriverCovariance k n q W)
    ((ginibreFrameConditionedRowKernel K hK (a,x)).map (ginibreFrameFullConditionedRowSiteReadout a x)).map U=
      ν.map (R ∘ U) := by
  intro K hK E U C R ν
  let S := K ⊗ₖ (1:M)
  let e := (Equiv.prodAssoc J I (Fin 2)).symm
  let P := gaussianConstraintResidual S (ginibreRowConstraintMatrix E)
  let V₀ := crossoverGaussianRowDriverPath (crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E))
  have hV : U ∘ euclideanCoordinateReadout e=V₀ := by
    funext z
    exact crossoverGaussianBlockPrefixPath_reindex_shearRow E z
  have hU : Measurable U := U.continuous.measurable
  have hE : Measurable (euclideanCoordinateReadout e) := (euclideanCoordinateReadout e).continuous.measurable
  have hR : Measurable (R : V→V) :=
    ((continuous_crossoverMatrixTerminalRegressionPath).comp (continuous_const.prodMk continuous_id)).measurable
  have hMap := map_crossoverCyclicProperComplexDriver k n hq hδ hBulk hW
  change (gaussianProperComplex S).map (euclideanCoordinateReadout e)=ν at hMap
  rw [map_ginibreFrameFullConditionedRowSiteReadout_eq_residual,Measure.map_map hU hE,hV,← hMap,
    Measure.map_map (hR.comp hU) hE,Function.comp_assoc,hV]
  exact (crossoverFrameShearRowPath_terminalProjection K hK a x).2.2.1.symm

set_option maxHeartbeats 6800000 in
theorem crossoverFrameCoupledShearPath_eq_terminalProjection
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n → ℝ) (x : X)
    (z : EuclideanSpace ℝ ((F ⊕ I) × Fin 2)) :
    let E := ginibreFrameClosingRowWeight a x
    let U := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    let C := crossoverMatrixRowEndpointCrossMoment (crossoverShearRowFreePathLaw K E)
    let R := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C)
    let w := ginibreFrameCoupledFreeRow K ((a, x), z)
    U (ginibreFrameFullConditionedRowSiteReadout a x w) =
      R (U (euclideanCoordinateReadout (ginibreFrameFullConditionedRowSiteIndex n k) z)) := by
  intro E U C R w
  let r := ginibreFrameGaussianRowIndex n k
  let g := Equiv.prodCongr r (Equiv.refl (Fin 2))
  let e := (Equiv.prodAssoc J I (Fin 2)).symm
  let f := ginibreFrameFullConditionedRowSiteIndex n k
  let Z := euclideanCoordinateReadout g.symm z
  let S := K ⊗ₖ (1:M)
  let A := ginibreRowConstraintMatrix E
  let P := gaussianConstraintResidual S A
  let S' := ginibreFrameReindexedRowCovariance (k := k) K
  let A' := ginibreFrameClosingGaussianConstraint a x
  let P' := gaussianConstraintResidual S' A'
  have hP : P' = P.submatrix r r := gaussianConstraintResidual_reindex K a x
  have hF (i : J × (I × Fin 2)) : g (f i) = e i := by
    rcases i with ⟨i, b, c⟩
    change (r (r.symm (i,b)), c) = ((i,b), c)
    rw [Equiv.apply_symm_apply]
  have hSite : ginibreFrameFullConditionedRowSiteReadout a x w =
      euclideanCoordinateReadout e (gaussianMatrixReadout (gaussianComplexMatrixRealification P) Z) := by
    unfold ginibreFrameFullConditionedRowSiteReadout
    rw [show ginibreFrameFullConditionedRowReadout a x w =
      gaussianMatrixReadout (gaussianComplexMatrixRealification P') z from
        ginibreFrameFullConditionedRowReadout_coupledFreeRow K hK a x z]
    ext i
    change (gaussianComplexMatrixRealification P' *ᵥ z.ofLp) (f i) =
      (gaussianComplexMatrixRealification P *ᵥ Z.ofLp) (e i)
    rw [hP, ← hF i]
    unfold Matrix.mulVec dotProduct
    apply Fintype.sum_equiv g
    intro j
    change gaussianComplexMatrixRealification (P.submatrix r r) (f i) j * z.ofLp j =
      gaussianComplexMatrixRealification P (g (f i)) (g j) * z.ofLp (g.symm (g j))
    rw [Equiv.symm_apply_apply]
    rfl
  have hFree : euclideanCoordinateReadout f z = euclideanCoordinateReadout e Z := by
    ext i
    change z.ofLp (f i) = z.ofLp (g.symm (e i))
    rw [← hF i, Equiv.symm_apply_apply]
  have hQ : (gaussianConstraintCovariance S (crossoverShearRowPrefixMatrix E 1)).PosDef := by
    rw [crossoverShearRowPrefixMatrix_one]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hProj := (crossoverProperComplexRowPath_terminalProjection
    (crossoverShearRowPrefixMatrix E) (hK.kronecker Matrix.PosDef.one).posSemidef hQ).1 Z
  simp only [crossoverShearRowPrefixMatrix_one] at hProj
  rw [hSite, hFree]
  change crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
      (euclideanCoordinateReadout e (gaussianMatrixReadout (gaussianComplexMatrixRealification P) Z)) =
    R (crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
      (euclideanCoordinateReadout e Z))
  rw [crossoverGaussianBlockPrefixPath_reindex_shearRow, crossoverGaussianBlockPrefixPath_reindex_shearRow]
  exact hProj.symm

end NHBandPoisson
