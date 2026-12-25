module

public import NHBandPoisson.GaussianConstraintCouplingLoss
public import NHBandPoisson.GinibreFrameFullConditionedRow

/-! The actual conditioned shear row is the residual of an
unrestricted cyclic Gaussian row. The total squared standardized
difference is uniformly bounded over the frozen lower frame. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "J" => Fin (n + 1)
local notation "I" => Fin k
local notation "B" => (Fin n × I) ⊕ I
local notation "E" => EuclideanSpace ℝ (B × Fin 2)

theorem ginibreFrameFullConditionedRow_gaussian_coupling
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    (gaussianProperComplex S).map R =
      (ginibreFrameConditionedRowKernel K hK (a, x)).map (ginibreFrameFullConditionedRowReadout a x) ∧
    W * (∑ i : B × Fin 2, ∫ z : E, (z i - R z i) ^ 2 ∂gaussianProperComplex S) ≤
      (3 / min (2 / 3 : ℝ) (2 * δ)) * k := by
  intro K hK S A P R
  let b := 3 / (min (2 / 3 : ℝ) (2 * δ) * W)
  have hS : S.PosDef := (hK.kronecker Matrix.PosDef.one).submatrix
    (ginibreFrameGaussianRowIndex n k).injective
  have hQ : (gaussianConstraintCovariance S A).PosDef := by
    rw [show gaussianConstraintCovariance S A = _ from
      gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance K a x]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hUpper : ((b : ℂ) • 1 - S).PosSemidef :=
    posSemidef_smul_one_sub_ginibreFrameReindexedRowCovariance (k := k)
      (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).2.2
  refine ⟨?_, ?_⟩
  · exact (gaussianProperComplex_map_matrix hS.posSemidef P).trans
      (map_ginibreFrameFullConditionedRowReadout K hK a x).symm
  · have h := sum_integral_sq_gaussianProperComplex_residual_coupling_le hS.posSemidef hUpper hQ
    refine (mul_le_mul_of_nonneg_left h hW.le).trans_eq ?_
    rw [Fintype.card_fin]
    unfold b
    field_simp


theorem map_ginibreFrameCoupledFreeRow
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n → ℝ)
    (x : Fin n → HermitianMatrixCoordinates k) :
    (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)).map
      (fun z ↦ ginibreFrameCoupledFreeRow K ((a, x), z)) =
      ginibreFrameConditionedRowKernel K hK (a, x) := by
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let A := ginibreFrameClosingGaussianConstraint a x
  let P := gaussianConstraintResidual S A
  let D : Matrix (Fin n × I) B ℂ := gaussianConstraintFreeReadout
  let T := gaussianMatrixReadout (gaussianComplexMatrixRealification (D * P))
  let U := ginibreComplexRowRealificationEquiv n k
  have hS : S.PosDef := (hK.kronecker Matrix.PosDef.one).submatrix
    (ginibreFrameGaussianRowIndex n k).injective
  change (gaussianProperComplex S).map (U.symm ∘ T) = _
  rw [← Measure.map_map U.symm.measurable T.continuous.measurable,
    gaussianProperComplex_map_matrix hS.posSemidef,
    ginibreFrameConditionedRowKernel_apply]
  congr 2
  unfold ginibreFrameConditionalRowCovariance
  change D * P * S * (D * P)ᴴ = D * (P * S * Pᴴ) * Dᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]


theorem ginibreFrameFullConditionedRowReadout_coupledFreeRow
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n → ℝ)
    (x : Fin n → HermitianMatrixCoordinates k) (z : E) :
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x
    let P := gaussianConstraintResidual S A
    ginibreFrameFullConditionedRowReadout a x (ginibreFrameCoupledFreeRow K ((a, x), z)) =
      gaussianMatrixReadout (gaussianComplexMatrixRealification P) z := by
  intro S A P
  let T := gaussianConstraintGraphEmbedding A
  let D : Matrix (Fin n × I) B ℂ := gaussianConstraintFreeReadout
  have hQ : (gaussianConstraintCovariance S A).PosDef := by
    rw [show gaussianConstraintCovariance S A = _ from
      gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance K a x]
    exact (ginibreFrameFrozenRow_regression K hK a x).1
  have hGraph : T * D * P = P := gaussianConstraintGraphEmbedding_residual S A
    (isUnit_det_ginibreFrameClosingGaussianConstraint_terminal a x)
    ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)
  unfold ginibreFrameFullConditionedRowReadout ginibreFrameCoupledFreeRow
  rw [MeasurableEquiv.apply_symm_apply]
  ext i
  change (gaussianComplexMatrixRealification T *ᵥ
    (gaussianComplexMatrixRealification (D * P) *ᵥ z.ofLp)) i =
      (gaussianComplexMatrixRealification P *ᵥ z.ofLp) i
  rw [Matrix.mulVec_mulVec, ← gaussianComplexMatrixRealification_mul, ← Matrix.mul_assoc]
  change ((gaussianComplexMatrixRealification (T * D * P)) *ᵥ z.ofLp) i = _
  rw [hGraph]

end NHBandPoisson
