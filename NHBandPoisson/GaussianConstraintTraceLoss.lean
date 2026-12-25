module

public import NHBandPoisson.GaussianConstraintCovariance
public import NHBandPoisson.GinibreWeightedCovarianceTrace

/-! The total covariance removed by Gaussian conditioning is bounded
by the dimension of the constraint times the original covariance
operator bound, independently of the constraint geometry. -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace NHBandPoisson

theorem gaussianConstraint_covariance_trace_loss_le
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {S : Matrix I I ℂ} {A : Matrix J I ℂ} {M : ℝ}
    (hS : S.PosSemidef) (hUpper : ((M : ℂ) • (1 : Matrix I I ℂ) - S).PosSemidef)
    (hC : (gaussianConstraintCovariance S A).PosDef) :
    let P := gaussianConstraintResidual S A
    (S - P * S * Pᴴ).trace.re ≤ M * Fintype.card J := by
  intro P
  let C := gaussianConstraintCovariance S A
  let B := CFC.sqrt S
  have hB : Bᴴ = B := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hBSq : B * B = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hSq : (((M : ℂ) • S) - S * S).PosSemidef := by
    have h := hUpper.conjTranspose_mul_mul_same B
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hBSq] at h
    have he : B * S * B = S * S := by
      calc
        _ = B * (B * B) * B := congrArg (fun T ↦ B * T * B) hBSq.symm
        _ = (B * B) * (B * B) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBSq]
    rwa [he] at h
  have hDiff : (((M : ℂ) • C) - A * (S * S) * Aᴴ).PosSemidef := by
    have h := hSq.mul_mul_conjTranspose_same A
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h
    simpa only [C, gaussianConstraintCovariance, Matrix.mul_assoc] using h
  have hInv : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hTrace := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre
    C⁻¹ _ hC.inv.posSemidef hDiff)).1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hInv,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, sub_zero, sub_nonneg] at hTrace
  rw [gaussianConstraintResidual_covariance_eq S A hInv, sub_sub_cancel]
  convert hTrace using 1
  unfold gaussianConstraintRegression
  change ((S * Aᴴ * C⁻¹) * A * S).trace.re = _
  rw [Matrix.mul_assoc (S * Aᴴ * C⁻¹) A S, Matrix.mul_assoc (S * Aᴴ),
    Matrix.trace_mul_comm (S * Aᴴ)]
  simp only [Matrix.mul_assoc]

end NHBandPoisson
