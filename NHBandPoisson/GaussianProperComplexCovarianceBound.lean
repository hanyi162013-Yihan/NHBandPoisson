module

public import NHBandPoisson.GaussianProperComplexRegression

/-! Loewner bounds for a proper complex Gaussian descend to the
real covariance with the factor one half. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

theorem gaussianComplexMatrixRealification_sub {I J : Type*} (A B : Matrix I J ℂ) :
    gaussianComplexMatrixRealification (A-B)=
      gaussianComplexMatrixRealification A-gaussianComplexMatrixRealification B := by
  ext p q
  simp only [gaussianComplexMatrixRealification,Matrix.sub_apply,Complex.sub_re,Complex.sub_im]
  split_ifs <;> ring

theorem gaussianProperComplexRealCovariance_bound {I : Type*} [Fintype I] [DecidableEq I]
    {S : Matrix I I ℂ} {b : ℝ} (h : ((b:ℂ) • 1-S).PosSemidef) :
    ((b/2:ℝ) • 1-gaussianProperComplexRealCovariance S).PosSemidef := by
  have h' := (posSemidef_gaussianComplexMatrixRealification h).smul (show 0≤(1/2:ℝ) by norm_num)
  rw [gaussianComplexMatrixRealification_sub,gaussianComplexMatrixRealification_real_smul,
    gaussianComplexMatrixRealification_one,smul_sub,smul_smul] at h'
  unfold gaussianProperComplexRealCovariance
  convert h' using 2
  ring

end NHBandPoisson
