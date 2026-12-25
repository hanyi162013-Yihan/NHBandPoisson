module

public import NHBandPoisson.GinibreRadialMonomial

/-! Rewrite the one-site translation directly against the square Wishart law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Module
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem ginibreScaledWishartDensityConstant_mul_tiltMass (w : ℝ) (hw : 0 < w) (k n : ℕ) :
    ginibreScaledWishartDensityConstant w k n * ginibreWishartTiltMass w k n =
      ginibreScaledWishartDensityConstant w k 0 := by
  let m := complexWishartDeterminantTiltMass k n
  let a := complexWishartSquareDensityConstant k
  let d := finrank ℝ (HermitianMatrixCoordinates k)
  have h0 : complexWishartDeterminantTiltMass k 0=1 := by
    unfold complexWishartDeterminantTiltMass
    apply Finset.prod_eq_one
    intro j _
    rw [add_zero]
    exact ENNReal.div_self (by exact_mod_cast Nat.factorial_ne_zero j) (ENNReal.natCast_ne_top _)
  have hPow : ENNReal.ofReal (w^(d+k*n))*ENNReal.ofReal (w⁻¹^(k*n)) =
      ENNReal.ofReal (w^d) := by
    rw [← ENNReal.ofReal_mul (by positivity),pow_add,mul_assoc,← mul_pow,
      mul_inv_cancel₀ hw.ne',one_pow,mul_one]
  change (a/m * ENNReal.ofReal (w^(d+k*n))) *
    (ENNReal.ofReal (w⁻¹^(k*n))*m) =
      (a/complexWishartDeterminantTiltMass k 0)*ENNReal.ofReal (w^(d+k*0))
  rw [h0,div_one,mul_zero,add_zero]
  calc
    _ = a*(m⁻¹*m)*(ENNReal.ofReal (w^(d+k*n))*ENNReal.ofReal (w⁻¹^(k*n))) := by
      rw [div_eq_mul_inv]
      ring
    _ = a*ENNReal.ofReal (w^d) := by
      rw [hPow,ENNReal.inv_mul_cancel (complexWishartDeterminantTiltMass_ne_zero k n)
        (complexWishartDeterminantTiltMass_ne_top k n),mul_one]

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreNormalizedRadialTest (w : ℝ) (n : ℕ) (Ξ : M) (φ : M → ℂ) : ℂ :=
  ((ginibreWishartTiltMass w k n).toReal⁻¹ : ℝ) •
    (Complex.exp (-(w:ℂ)*Ξ.trace) *
      ∫ A, (A+Ξ).det^n * φ A ∂ginibreScaledWishartLaw w k k)

theorem ginibreNormalizedRadialTest_eq_integral (w : ℝ) (hw : 0 < w) (n : ℕ)
    (Ξ : M) (φ : M → ℂ) (hφ : Measurable φ) :
    ginibreNormalizedRadialTest w n Ξ φ =
      (ginibreScaledWishartDensityConstant w k n).toReal •
        (Complex.exp (-(w:ℂ)*Ξ.trace) *
          ∫ x in ginibreRadialCone k 0, Complex.exp (-(w:ℂ)*(hermitianMatrixOfCoordinates x).trace) *
            (hermitianMatrixOfCoordinates x+Ξ).det^n * φ (hermitianMatrixOfCoordinates x)) := by
  let F (A : M) := (A+Ξ).det^n*φ A
  have hC : Continuous (fun A : M ↦ (A+Ξ).det^n) := (continuous_id.add continuous_const).matrix_det.pow n
  have hF : Measurable F := hC.measurable.mul hφ
  have hI := integral_ginibreScaledWishartLaw_eq_radialWeight w hw 0 F hF
  simp only [Nat.add_zero,ginibreComplexRadialWeight,pow_zero,mul_one,F] at hI
  unfold ginibreNormalizedRadialTest
  rw [hI]
  have hEx (x : HermitianMatrixCoordinates k) :
      Complex.exp (-(w:ℂ)*(hermitianMatrixOfCoordinates x).trace) *
          ((hermitianMatrixOfCoordinates x+Ξ).det^n * φ (hermitianMatrixOfCoordinates x)) =
      Complex.exp (-(w:ℂ)*(hermitianMatrixOfCoordinates x).trace) *
          (hermitianMatrixOfCoordinates x+Ξ).det^n * φ (hermitianMatrixOfCoordinates x) :=
    (mul_assoc _ _ _).symm
  simp_rw [hEx]
  have hMass₀ : ginibreWishartTiltMass w k n ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (complexWishartDeterminantTiltMass_ne_zero k n)
  have hMass₁ : ginibreWishartTiltMass w k n ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top k n)
  have hMass : (ginibreWishartTiltMass w k n).toReal ≠ 0 :=
    (ENNReal.toReal_pos hMass₀ hMass₁).ne'
  have h := congrArg ENNReal.toReal (ginibreScaledWishartDensityConstant_mul_tiltMass w hw k n)
  rw [ENNReal.toReal_mul] at h
  rw [← h]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp [show ((ginibreWishartTiltMass w k n).toReal : ℂ) ≠ 0 by exact_mod_cast hMass]

end NHBandPoisson
