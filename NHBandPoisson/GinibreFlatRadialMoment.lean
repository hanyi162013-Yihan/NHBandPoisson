module

public import NHBandPoisson.GinibreRedistributedPolarIntegral
public import NHBandPoisson.GinibreFlatNormalizationStirling

/-! The unit-scale Wishart determinant factor in the flat compact normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder NNReal

namespace NHBandPoisson

local notation "M" k => Matrix (Fin k) (Fin k) ℂ

theorem ginibreScaledWishartLaw_one (r k : ℕ) :
    ginibreScaledWishartLaw 1 r k=complexWishartLaw r k := by
  simp [ginibreScaledWishartLaw]

theorem integral_complexWishartLaw_square_det_pow (k n : ℕ) :
    (∫ R : M k, R.det^n ∂complexWishartLaw k k)=(ginibreFlatFactorialMoment n k:ℂ) := by
  have hPD : ∀ᵐ R ∂complexWishartLaw k k, (R:M k).PosDef := by
    simpa only [NNReal.coe_one,ginibreScaledWishartLaw_one] using
      ae_ginibreScaledWishartLaw_posDef (k:=k) 1 (by norm_num)
  have hN : ∀ᵐ R ∂complexWishartLaw k k, 0≤(R:M k).det.re^n := hPD.mono fun R hR ↦
    pow_nonneg (Complex.nonneg_iff.mp hR.posSemidef.det_nonneg).1 _
  have hr : (∫ R : M k, R.det.re^n ∂complexWishartLaw k k)=ginibreFlatFactorialMoment n k := by
    rw [integral_eq_lintegral_of_nonneg_ae hN
      ((Complex.continuous_re.comp continuous_id.matrix_det).pow n).aestronglyMeasurable,
      lintegral_complexWishartLaw_square_det_pow]
    simp only [ginibreFlatFactorialMoment,ENNReal.toReal_prod,ENNReal.toReal_div,ENNReal.toReal_natCast,Nat.add_comm n]
  have hEq : (fun R : M k ↦ R.det^n) =ᵐ[complexWishartLaw k k]
      (fun R : M k ↦ ((R.det.re^n:ℝ):ℂ)) := by
    filter_upwards [hPD] with R hR
    have him : R.det.im=0 := (Complex.nonneg_iff.mp hR.posSemidef.det_nonneg).2.symm
    have hRe : (R.det.re:ℂ)=R.det := by apply Complex.ext <;> simp [him]
    change R.det^n=((R.det.re^n:ℝ):ℂ)
    rw [Complex.ofReal_pow,hRe]
  rw [integral_congr_ae hEq,integral_complex_ofReal,hr]

theorem integral_ginibreFlatGramDeterminant (k n : ℕ) :
    (∫ X : M k, ((Xᴴ).det*X.det)^n ∂circularGaussianRowArrayLaw (Fin k) (Fin k) (1/2)) =
      (ginibreFlatFactorialMoment n k:ℂ) := by
  rw [← integral_complexWishartLaw_square_det_pow k n,complexWishartLaw]
  have hMeas : Continuous (fun R : M k ↦ R.det^n) := continuous_id.matrix_det.pow _
  rw [integral_map continuous_complexWishartColumnGram.measurable.aemeasurable
    hMeas.aestronglyMeasurable]
  simp only [complexWishartColumnGram,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_transpose]

end NHBandPoisson
