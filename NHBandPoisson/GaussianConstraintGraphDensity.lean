module

public import NHBandPoisson.GaussianConstraintGraphPrecision
public import NHBandPoisson.GaussianProperComplexDensity
public import NHBandPoisson.GinibreSpecialDeterminantBounds

/-! The ambient Gaussian density on the closing graph factors into the
free conditional density, the constraint density at zero, and the terminal Jacobian. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

theorem inv_gaussianProperComplexRealCovariance {I : Type*} [Fintype I] [DecidableEq I]
    {S : Matrix I I ℂ} (hS : S.PosDef) :
    (gaussianProperComplexRealCovariance S)⁻¹=(2:ℝ) • gaussianComplexMatrixRealification S⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [gaussianProperComplexRealCovariance]
  change ((2:ℝ) • gaussianComplexMatrixRealification S⁻¹)*
    ((1/2:ℝ) • gaussianComplexMatrixRealification S)=_
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← gaussianComplexMatrixRealification_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),
    gaussianComplexMatrixRealification_one]
  norm_num

variable {F J : Type*} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]

theorem gaussianProperComplexDensity_graph_factor
    {S : Matrix (F ⊕ J) (F ⊕ J) ℂ} (hS : S.PosDef)
    (A : Matrix J (F ⊕ J) ℂ) (hA : IsUnit A.toCols₂.det)
    (hQ : (gaussianConstraintCovariance S A).PosDef)
    (x : EuclideanSpace ℝ (F × Fin 2)) :
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    let T := gaussianConstraintGraphEmbedding A
    let Q := gaussianConstraintCovariance S A
    let C := B*(P*S*Pᴴ)*Bᴴ
    gaussianProperComplexDensity S (gaussianMatrixReadout (gaussianComplexMatrixRealification T) x) =
      ‖A.toCols₂.det‖^2*gaussianProperComplexDensity Q 0*gaussianProperComplexDensity C x := by
  intro B P T Q C
  have hC : C.PosDef := posDef_gaussianConstraintFreeCovariance hS A hA hQ
  obtain ⟨_,_,hPrec⟩ := gaussianConstraintGraphEmbedding_precision hS A hA hQ
  let R := gaussianComplexMatrixRealification T
  let z := gaussianMatrixReadout R x
  have hKR : Rᵀ*(gaussianProperComplexRealCovariance S)⁻¹*R =
      (gaussianProperComplexRealCovariance C)⁻¹ := by
    unfold R
    rw [inv_gaussianProperComplexRealCovariance hS,inv_gaussianProperComplexRealCovariance hC,
      ← gaussianComplexMatrixRealification_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,
      ← gaussianComplexMatrixRealification_mul,← gaussianComplexMatrixRealification_mul]
    congr 1
    exact congrArg gaussianComplexMatrixRealification hPrec
  have hz : z.ofLp=R *ᵥ x.ofLp := by funext i; exact gaussianMatrixReadout_eval R x i
  have hQuad : z ⬝ᵥ (gaussianProperComplexRealCovariance S)⁻¹ *ᵥ z =
      x ⬝ᵥ (gaussianProperComplexRealCovariance C)⁻¹ *ᵥ x := by
    rw [hz,dotProduct_comm (R *ᵥ x.ofLp),← Matrix.dotProduct_transpose_mulVec R x.ofLp
      ((gaussianProperComplexRealCovariance S)⁻¹ *ᵥ (R *ᵥ x.ofLp)),
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hKR]
  have hD := congrArg Complex.re (det_gaussianConstraintFreeCovariance A hQ)
  change (C.det*Q.det).re=(S.det*(A.toCols₂ᴴ*A.toCols₂).det).re at hD
  have hCi := (Complex.nonneg_iff.mp hC.det_pos.le).2.symm
  have hSi := (Complex.nonneg_iff.mp hS.det_pos.le).2.symm
  rw [Complex.mul_re,Complex.mul_re,hCi,hSi,zero_mul,zero_mul,sub_zero,sub_zero,
    det_re_adjoint_mul_self] at hD
  have hDet : (Real.pi^Fintype.card F*C.det.re)*(Real.pi^Fintype.card J*Q.det.re)=
      ‖A.toCols₂.det‖^2*(Real.pi^Fintype.card (F ⊕ J)*S.det.re) := by
    rw [Fintype.card_sum,pow_add]
    calc
      _ = (Real.pi^Fintype.card F*Real.pi^Fintype.card J)*(C.det.re*Q.det.re) := by ring
      _ = _ := by rw [hD]; ring
  have hDens :
      (Real.pi^Fintype.card (F ⊕ J)*S.det.re)⁻¹ =
        ‖A.toCols₂.det‖^2*(Real.pi^Fintype.card J*Q.det.re)⁻¹*
          (Real.pi^Fintype.card F*C.det.re)⁻¹ := by
    have hn : ‖A.toCols₂.det‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hA.ne_zero)
    calc
      _ = ‖A.toCols₂.det‖^2*(‖A.toCols₂.det‖^2*(Real.pi^Fintype.card (F ⊕ J)*S.det.re))⁻¹ := by
        rw [mul_inv (‖A.toCols₂.det‖^2) (Real.pi^Fintype.card (F ⊕ J)*S.det.re),
          ← mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _ = _ := by rw [← hDet,mul_inv]; ring
  rw [gaussianProperComplexDensity_zero]
  change gaussianProperComplexDensity S z=_
  unfold gaussianProperComplexDensity
  rw [hQuad,hDens,mul_assoc]

end NHBandPoisson
