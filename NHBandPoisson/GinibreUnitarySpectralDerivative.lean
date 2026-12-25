module

public import NHBandPoisson.GinibreUnitarySpectralJacobian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The eigenangle and conjugation path gives the computed tangent
map after left translation back to the identity. -/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreUnitarySpectralCurve (z : Fin k → ℂ) (x : HermitianMatrixCoordinates k) (t : ℝ) : M :=
  exp (t • (Complex.I • hermitianMatrixOfCoordinates x)) * Matrix.diagonal z *
    exp (t • (Complex.I • Matrix.diagonal (fun i ↦ (x.1 i : ℂ)))) *
    exp (t • ((-Complex.I) • hermitianMatrixOfCoordinates x))

theorem ginibreUnitarySpectralCurve_eq_shifted_angles (θ : Fin k → ℝ)
    (x : HermitianMatrixCoordinates k) (t : ℝ) :
    ginibreUnitarySpectralCurve (fun i ↦ Complex.exp (Complex.I*(θ i:ℂ))) x t =
      exp (t • (Complex.I • hermitianMatrixOfCoordinates x)) *
        Matrix.diagonal (fun i ↦ Complex.exp (Complex.I*((θ i+t*x.1 i:ℝ):ℂ))) *
        exp (t • ((-Complex.I) • hermitianMatrixOfCoordinates x)) := by
  unfold ginibreUnitarySpectralCurve
  have hD : t • (Complex.I • Matrix.diagonal (fun i ↦ (x.1 i : ℂ))) =
      Matrix.diagonal (fun i ↦ Complex.I*((t*x.1 i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,Complex.real_smul,smul_eq_mul,
        Complex.ofReal_mul]
      ring
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hD,Matrix.exp_diagonal,Matrix.mul_assoc _ (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,Pi.coe_exp,← Complex.exp_eq_exp_ℂ]

theorem hasDerivAt_ginibreUnitarySpectralCurve_leftTrivialized
    {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖=1) (x : HermitianMatrixCoordinates k) :
    HasDerivAt (fun t ↦ (-Complex.I) •
      (Matrix.diagonal (fun i ↦ star (z i))*ginibreUnitarySpectralCurve z x t))
      (Matrix.diagonal (fun i ↦ (x.1 i : ℂ)) +
        (Matrix.diagonal (fun i ↦ star (z i)) * hermitianMatrixOfCoordinates x *
          Matrix.diagonal z-hermitianMatrixOfCoordinates x)) 0 := by
  let Z := Matrix.diagonal z
  let Y := Matrix.diagonal (fun i ↦ star (z i))
  let H := hermitianMatrixOfCoordinates x
  let D := Matrix.diagonal (fun i ↦ (x.1 i : ℂ))
  have h1 : Y*Z = 1 := by
    unfold Y Z
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    change star (z i)*z i=1
    rw [Complex.star_def,Complex.conj_mul',hz]
    norm_num
  have hExp (A : M) : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const A (0:ℝ)
  have hE := (((hExp (Complex.I • H)).mul_const Z).mul (hExp (Complex.I • D))).mul
    (hExp ((-Complex.I) • H))
  simp only [Pi.mul_apply,zero_smul,exp_zero,one_mul,mul_one] at hE
  have h := (hE.const_mul Y).const_smul (-Complex.I)
  change HasDerivAt (fun t ↦ (-Complex.I) • (Y*ginibreUnitarySpectralCurve z x t)) _ _ at h
  convert h using 1
  change D+(Y*H*Z-H) = (-Complex.I) • (Y*((Complex.I • H)*Z+
    Z*(Complex.I • D)+Z*((-Complex.I) • H)))
  rw [Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc Y Z _,← Matrix.mul_assoc Y Z _,h1,
    Matrix.one_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc]
  have hI : (-Complex.I)*Complex.I=1 := by rw [neg_mul,Complex.I_mul_I,neg_neg]
  have hII : (-Complex.I)*(-Complex.I)=-(1:ℂ) := by rw [neg_mul_neg,Complex.I_mul_I]
  simp only [smul_add,smul_smul,hI,hII,one_smul]
  rw [neg_smul,one_smul]
  abel

theorem hermitianMatrixReadout_deriv_ginibreUnitarySpectralCurve
    {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖=1) (x : HermitianMatrixCoordinates k) :
    hermitianMatrixReadout (deriv (fun t ↦ (-Complex.I) •
      (Matrix.diagonal (fun i ↦ star (z i))*ginibreUnitarySpectralCurve z x t)) 0) =
      ginibreUnitarySpectralTangent z x := by
  rw [(hasDerivAt_ginibreUnitarySpectralCurve_leftTrivialized hz x).deriv,
    ginibreUnitarySpectralTangent_eq_readout hz]

end NHBandPoisson
