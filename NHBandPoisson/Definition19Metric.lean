module

public import NHBandPoisson.CrossoverCompactEnergyChartCutoff
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Frobenius normal coordinates on U(k). The map x ↦ iH(x) is an
isometry onto the skew-Hermitian tangent space. Left translation gives
the tangent space at any point. Along each radial exponential the
ambient acceleration is perpendicular to this entire space. -/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k × Fin k → ℝ)
local notation "G" => ComplexUnitary (Fin k)

def definition19Velocity (x : V) : M :=
  Complex.I • crossoverCompactFrobeniusCoordinates k x

theorem definition19Velocity_skew (x : V) :
    (definition19Velocity x)ᴴ = -definition19Velocity x := by
  simp only [definition19Velocity, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    (isHermitian_crossoverCompactFrobeniusCoordinates x).eq, neg_smul]

theorem definition19Unitary_metric (U : G) (x y : V) :
    ((U.val * definition19Velocity x)ᴴ * (U.val * definition19Velocity y)).trace.re =
      ∑ p, x p * y p := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
    complexUnitary_conjTranspose_mul, Matrix.one_mul, definition19Velocity_skew]
  unfold definition19Velocity
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]
  exact trace_re_crossoverCompactFrobeniusCoordinates_mul x y

/-- The tangent equation is obtained by differentiating UᴴU = I. -/
theorem definition19Unitary_span (U : G) (Z : M) :
    Zᴴ * U.val + U.valᴴ * Z = 0 ↔ ∃ x : V, Z = U.val * definition19Velocity x := by
  constructor
  · intro h
    let H := (-Complex.I) • (U.valᴴ * Z)
    have hZ := eq_neg_of_add_eq_zero_left h
    have hH : H.IsHermitian := by
      change Hᴴ = H
      unfold H
      rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        conjTranspose_mul, conjTranspose_conjTranspose, hZ, smul_neg, neg_smul]
    refine ⟨crossoverCompactFrobeniusReadout k H, ?_⟩
    rw [definition19Velocity, crossoverCompactFrobeniusCoordinates_readout k H hH]
    unfold H
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← Matrix.mul_assoc,
      complexUnitary_mul_conjTranspose, Matrix.one_mul]
  · rintro ⟨x,rfl⟩
    rw [conjTranspose_mul, Matrix.mul_assoc, complexUnitary_conjTranspose_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, complexUnitary_conjTranspose_mul, Matrix.one_mul,
      definition19Velocity_skew, neg_add_cancel]

def definition19UnitaryRay (U : G) (x : V) (s : ℝ) : G :=
  U * ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 (s • x))

theorem definition19UnitaryRay_origin (U : G) (x : V) :
    definition19UnitaryRay U x 0 = U := by
  have h : crossoverCompactHeatCoordinates 1 (0 : V) = 0 := by
    funext p
    simp [crossoverCompactHeatCoordinates]
  rw [definition19UnitaryRay, zero_smul, h, ginibreHermitianCoordinateExp_zero, mul_one]

theorem definition19UnitaryRay_deriv (U : G) (x : V) (t : ℝ) :
    HasDerivAt (fun s ↦ (definition19UnitaryRay U x s).val)
      ((definition19UnitaryRay U x t).val * definition19Velocity x) t := by
  have h (s : ℝ) : (definition19UnitaryRay U x s).val =
      U.val * exp (s • definition19Velocity x) := by
    change U.val * (ginibreHermitianCoordinateExp _).val = _
    rw [ginibreHermitianCoordinateExp_crossoverCompactHeatCoordinates_one_val,
      map_smul, smul_comm Complex.I s]
    rfl
  simp only [h, Matrix.mul_assoc]
  exact (hasDerivAt_exp_smul_const (definition19Velocity x) t).const_mul U.val

/-- In the induced Frobenius metric the radial curves are geodesics. -/
theorem definition19UnitaryRay_normal (U : G) (x : V) (t : ℝ) :
    let u := (definition19UnitaryRay U x t).val
    let A := u * definition19Velocity x * definition19Velocity x
    HasDerivAt (fun s ↦ (definition19UnitaryRay U x s).val * definition19Velocity x) A t ∧
      ∀ Z : M, Zᴴ * u + uᴴ * Z = 0 → (Aᴴ * Z).trace.re = 0 := by
  intro u A
  refine ⟨(definition19UnitaryRay_deriv U x t).mul_const _, ?_⟩
  intro Z hZ
  have h : Zᴴ * u = -(uᴴ * Z) := eq_neg_of_add_eq_zero_left hZ
  let X := definition19Velocity x
  have hx : Xᴴ = -X := definition19Velocity_skew _
  have hTr : (Aᴴ * Z)ᴴ.trace = -(Aᴴ * Z).trace := by
    change ((u * X * X)ᴴ * Z)ᴴ.trace = -((u * X * X)ᴴ * Z).trace
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
      conjTranspose_mul, conjTranspose_mul, hx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc (uᴴ * Z), Matrix.trace_mul_comm (uᴴ * Z)]
    simp only [Matrix.mul_assoc]
  rw [trace_conjTranspose] at hTr
  have ht := congrArg Complex.re hTr
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at ht
  linarith

end NHBandPoisson
