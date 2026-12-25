module

public import NHBandPoisson.GaussianProperComplexRegression
public import NHBandPoisson.GaussianPrecisionDensity

/-! The density of a nondegenerate proper complex Gaussian at zero is
the inverse of its complex covariance determinant times the Gaussian factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem det_re_pos_of_posDef {S : Matrix I I ℂ} (hS : S.PosDef) : 0<S.det.re := by
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp hS.det_pos.le
  refine lt_of_le_of_ne hre ?_
  intro he
  apply hS.det_pos.ne'
  exact Complex.ext (he.symm.trans Complex.zero_re.symm) (him.symm.trans Complex.zero_im.symm)

theorem sqrt_det_gaussianProperComplexRealCovariance {S : Matrix I I ℂ} (hS : S.PosDef) :
    Real.sqrt (gaussianProperComplexRealCovariance S).det =
      (1/2:ℝ)^Fintype.card I*S.det.re := by
  have hre := det_re_pos_of_posDef hS
  have him := (Complex.nonneg_iff.mp hS.det_pos.le).2.symm
  rw [gaussianProperComplexRealCovariance,Matrix.det_smul,
    gaussianComplexMatrixRealification_eq_realCovariance,det_realCovarianceOfComplexGram_one,
    Fintype.card_prod,Fintype.card_fin,pow_mul _ (Fintype.card I) 2,
    Complex.normSq_apply,him,mul_zero,add_zero,← pow_two,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_sq hre.le]

theorem posDef_gaussianProperComplexRealCovariance {S : Matrix I I ℂ} (hS : S.PosDef) :
    (gaussianProperComplexRealCovariance S).PosDef := by
  apply (posSemidef_gaussianProperComplexRealCovariance hS.posSemidef).posDef_iff_det_ne_zero.mpr
  intro hz
  have h := sqrt_det_gaussianProperComplexRealCovariance hS
  rw [hz,Real.sqrt_zero] at h
  exact (mul_pos (by positivity) (det_re_pos_of_posDef hS)).ne' h.symm

def gaussianProperComplexDensity (S : Matrix I I ℂ) (x : EuclideanSpace ℝ (I × Fin 2)) : ℝ :=
  (Real.pi^Fintype.card I*S.det.re)⁻¹*
    Real.exp (-(x ⬝ᵥ (gaussianProperComplexRealCovariance S)⁻¹ *ᵥ x)/2)

theorem gaussianProperComplexDensity_zero (S : Matrix I I ℂ) :
    gaussianProperComplexDensity S 0=(Real.pi^Fintype.card I*S.det.re)⁻¹ := by
  simp [gaussianProperComplexDensity]

theorem gaussianProperComplexDensity_pos {S : Matrix I I ℂ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (I × Fin 2)) : 0<gaussianProperComplexDensity S x := by
  have h := det_re_pos_of_posDef hS
  unfold gaussianProperComplexDensity
  positivity

theorem continuous_gaussianProperComplexDensity (S : Matrix I I ℂ) :
    Continuous (gaussianProperComplexDensity S) := by
  unfold gaussianProperComplexDensity dotProduct Matrix.mulVec
  fun_prop

theorem gaussianProperComplex_eq_withDensity {S : Matrix I I ℂ} (hS : S.PosDef) :
    gaussianProperComplex S=volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianProperComplexDensity S x)) := by
  let d := Fintype.card I
  have hC : (Real.sqrt (gaussianProperComplexRealCovariance S).det)⁻¹*
      (Real.sqrt (2*Real.pi))⁻¹^Fintype.card (I × Fin 2)=(Real.pi^d*S.det.re)⁻¹ := by
    rw [sqrt_det_gaussianProperComplexRealCovariance hS,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_comm d 2,pow_mul _ 2 d,inv_pow,Real.sq_sqrt (by positivity),inv_pow,← mul_inv]
    congr 1
    rw [mul_comm _ S.det.re,mul_assoc,← mul_pow,show (1/2:ℝ)*(2*Real.pi)=Real.pi by ring,mul_comm]
  unfold gaussianProperComplex
  rw [multivariateGaussian_zero_eq_precisionDensity (posDef_gaussianProperComplexRealCovariance hS),hC]
  rfl

end NHBandPoisson
