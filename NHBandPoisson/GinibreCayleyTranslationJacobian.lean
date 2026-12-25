module

public import NHBandPoisson.GinibreCayleyTranslationDerivative
public import NHBandPoisson.GinibreRealCongruenceDeterminant
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The Cayley density cancels the real Jacobian of every left translation. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "I" => Fin k × Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (I → ℝ)

def ginibreCayleyCoordinateTranslation (u : U) (x : V) : V :=
  ginibreHermitianCoordinateReadout k (ginibreCayleyTranslation u (ginibreHermitianCoordinateMap k x))

def ginibreCayleyTranslationJacobian (u : U) (x : V) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (ginibreCayleyCoordinateTranslation u) x (Pi.single j 1) i

theorem ginibreCayleyTranslationJacobian_eq_congruence (u : U) (x : V)
    (hQ : IsUnit (ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)).det) :
    ginibreCayleyTranslationJacobian u x =
      (4:ℝ) • ginibreRealHermitianCongruenceMatrix
        ((ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x))⁻¹)ᴴ := by
  let H := ginibreHermitianCoordinateMap k x
  let rd := ginibreHermitianCoordinateReadout k
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have h := (hasFDerivAt_ginibreCayleyTranslation u H hH hQ).restrictScalars ℝ
  have hD := rd.hasFDerivAt.comp x (h.comp x (ginibreHermitianCoordinateMap k).hasFDerivAt)
  ext i j
  let Q := ginibreCayleyTranslationQ u H
  let Y := ginibreHermitianCoordinateMap k (Pi.single j 1)
  have ha := congrArg (fun D : V →L[ℝ] V ↦ D (Pi.single j 1) i) hD.fderiv
  change fderiv ℝ (ginibreCayleyCoordinateTranslation u) x (Pi.single j 1) i =
    rd (ginibreCayleyTranslationDerivative u H Y) i at ha
  change fderiv ℝ (ginibreCayleyCoordinateTranslation u) x (Pi.single j 1) i =
    (4:ℝ) • rd (Q⁻¹ᴴ*Y*(Q⁻¹ᴴ)ᴴ) i
  rw [ha,ginibreCayleyTranslationDerivative_apply,Matrix.conjTranspose_conjTranspose]
  change rd ((4:ℝ) • (Q⁻¹ᴴ*Y*Q⁻¹)) i = (4:ℝ) • rd (Q⁻¹ᴴ*Y*Q⁻¹) i
  rw [map_smul,Pi.smul_apply]

theorem det_ginibreCayleyTranslationJacobian (u : U) (x : V)
    (hQ : IsUnit (ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)).det) :
    (ginibreCayleyTranslationJacobian u x).det =
      (4:ℝ)^(k*k)*‖(ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)).det‖⁻¹^(2*k) := by
  rw [ginibreCayleyTranslationJacobian_eq_congruence u x hQ,Matrix.det_smul,
    det_ginibreRealHermitianCongruenceMatrix,Matrix.det_conjTranspose,norm_star,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,Fintype.card_prod,Fintype.card_fin]

theorem norm_det_ginibreCayleyTranslation_denominator (u : U) (H : M)
    (hQ : IsUnit (ginibreCayleyTranslationQ u H).det) :
    ‖(ginibreCayleyDenominator (ginibreCayleyTranslation u H)).det‖ =
      (2:ℝ)^k*‖(ginibreCayleyDenominator H).det‖*‖(ginibreCayleyTranslationQ u H).det‖⁻¹ := by
  rw [ginibreCayleyTranslation_denominator u H hQ,Matrix.det_smul,Matrix.det_mul,
    norm_mul,norm_mul,norm_pow,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,
    Fintype.card_fin]
  norm_num
  ring

def ginibreCayleyDensity (H : M) : ℝ :=
  (‖(ginibreCayleyDenominator H).det‖^(2*k))⁻¹

theorem ginibreCayleyDensity_mul_abs_det_translation (u : U) (x : V)
    (hQ : IsUnit (ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)).det) :
    ginibreCayleyDensity (ginibreCayleyTranslation u (ginibreHermitianCoordinateMap k x)) *
      |(ginibreCayleyTranslationJacobian u x).det| =
    ginibreCayleyDensity (ginibreHermitianCoordinateMap k x) := by
  let H := ginibreHermitianCoordinateMap k x
  let A := ‖(ginibreCayleyDenominator H).det‖
  let B := ‖(ginibreCayleyTranslationQ u H).det‖
  have hB : 0<B := norm_pos_iff.mpr hQ.ne_zero
  have hA : 0<A := by
    have hH : H.IsHermitian := by
      dsimp only [H]
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates x
    exact norm_pos_iff.mpr (isUnit_det_ginibreCayleyDenominator H hH).ne_zero
  rw [ginibreCayleyDensity,ginibreCayleyDensity,norm_det_ginibreCayleyTranslation_denominator u H hQ,
    det_ginibreCayleyTranslationJacobian u x hQ]
  change (((2:ℝ)^k*A*B⁻¹)^(2*k))⁻¹*|(4:ℝ)^(k*k)*(B⁻¹)^(2*k)|=(A^(2*k))⁻¹
  rw [abs_of_nonneg (by positivity),mul_pow,mul_pow]
  have hPow : ((2:ℝ)^k)^(2*k)=(4:ℝ)^(k*k) := by
    rw [← pow_mul,show k*(2*k)=2*(k*k) by ring,pow_mul]
    norm_num
  rw [hPow]
  field_simp

end NHBandPoisson
