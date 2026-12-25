module

public import NHBandPoisson.HermitianMatrixCoordinates
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.Matrix.Spectrum

/-! Congruence on the independent real and complex Hermitian entries. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

def hermitianMatrixReadoutLinear (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] HermitianMatrixCoordinates k where
  toFun := hermitianMatrixReadout
  map_add' := hermitianMatrixReadout_add
  map_smul' a A := by
    apply Prod.ext
    · funext i
      exact Complex.smul_re a (A i i)
    · rfl

def hermitianMatrixOfCoordinatesLinear (k : ℕ) :
    HermitianMatrixCoordinates k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ where
  toFun := hermitianMatrixOfCoordinates
  map_add' x y := by
    let A := hermitianMatrixOfCoordinates x
    let B := hermitianMatrixOfCoordinates y
    have h : (A+B).IsHermitian :=
      (isHermitian_hermitianMatrixOfCoordinates x).add (isHermitian_hermitianMatrixOfCoordinates y)
    change hermitianMatrixOfCoordinates (x+y) = A+B
    calc
      _ = hermitianMatrixOfCoordinates (hermitianMatrixReadout (A+B)) := by
        unfold A B
        rw [hermitianMatrixReadout_add,hermitianMatrixReadout_ofCoordinates,hermitianMatrixReadout_ofCoordinates]
      _ = _ := hermitianMatrixOfCoordinates_readout _ h
  map_smul' a x := by
    let A := hermitianMatrixOfCoordinates x
    have h := (hermitianMatrixReadoutLinear k).map_smul a A
    change hermitianMatrixReadout (a • A) = a • hermitianMatrixReadout A at h
    have hx : hermitianMatrixReadout A = x := hermitianMatrixReadout_ofCoordinates x
    rw [hx] at h
    have hA : (a • A).IsHermitian := by
      exact (isHermitian_hermitianMatrixOfCoordinates x).smul
        (IsSelfAdjoint.all a)
    change hermitianMatrixOfCoordinates (a • x) = a • A
    rw [← h]
    exact hermitianMatrixOfCoordinates_readout _ hA

def hermitianMatrixCongruence {k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ) :
    HermitianMatrixCoordinates k →ₗ[ℝ] HermitianMatrixCoordinates k :=
  (hermitianMatrixReadoutLinear k).comp
    ((mulRightLinearMap (Fin k) ℝ Tᴴ).comp
      ((mulLeftLinearMap (Fin k) ℝ T).comp (hermitianMatrixOfCoordinatesLinear k)))

theorem hermitianMatrixCongruence_apply {k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ)
    (x : HermitianMatrixCoordinates k) :
    hermitianMatrixCongruence T x =
      hermitianMatrixReadout (T * hermitianMatrixOfCoordinates x * Tᴴ) := rfl

theorem hermitianMatrixOfCoordinates_congruence {k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ)
    (x : HermitianMatrixCoordinates k) :
    hermitianMatrixOfCoordinates (hermitianMatrixCongruence T x) =
      T * hermitianMatrixOfCoordinates x * Tᴴ := by
  rw [hermitianMatrixCongruence_apply,hermitianMatrixOfCoordinates_readout]
  have h : (hermitianMatrixOfCoordinates x)ᴴ = hermitianMatrixOfCoordinates x :=
    isHermitian_hermitianMatrixOfCoordinates x
  change (T * hermitianMatrixOfCoordinates x * Tᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h,Matrix.mul_assoc]

@[simp] theorem hermitianMatrixCongruence_one (k : ℕ) :
    hermitianMatrixCongruence (1 : Matrix (Fin k) (Fin k) ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [hermitianMatrixCongruence_apply,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    hermitianMatrixReadout_ofCoordinates,LinearMap.id_apply]

theorem hermitianMatrixCongruence_mul {k : ℕ} (T S : Matrix (Fin k) (Fin k) ℂ) :
    hermitianMatrixCongruence (T*S) =
      (hermitianMatrixCongruence T).comp (hermitianMatrixCongruence S) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,hermitianMatrixCongruence_apply T,
    hermitianMatrixCongruence_apply (T*S),hermitianMatrixOfCoordinates_congruence,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

def hermitianMatrixCongruenceEquiv {k : ℕ} (T : (Matrix (Fin k) (Fin k) ℂ)ˣ) :
    HermitianMatrixCoordinates k ≃ₗ[ℝ] HermitianMatrixCoordinates k :=
  LinearEquiv.ofLinearMap (hermitianMatrixCongruence (T : Matrix _ _ ℂ))
    (hermitianMatrixCongruence (↑T⁻¹ : Matrix _ _ ℂ))
    (by rw [← hermitianMatrixCongruence_mul,Units.mul_inv,hermitianMatrixCongruence_one])
    (by rw [← hermitianMatrixCongruence_mul,Units.inv_mul,hermitianMatrixCongruence_one])

theorem hermitianMatrixCongruence_diagonal_apply {k : ℕ} (d : Fin k → ℝ)
    (x : HermitianMatrixCoordinates k) :
    hermitianMatrixCongruence (Matrix.diagonal (fun i ↦ (d i : ℂ))) x =
      ((fun i ↦ (d i)^2*x.1 i),fun a ↦ (d a.1*d a.2.val) • x.2 a) := by
  let A := hermitianMatrixOfCoordinates x
  let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hD : Dᴴ = D := by simp [D,Matrix.diagonal_conjTranspose]
  have h (i j : Fin k) : (D*A*Dᴴ) i j = (d i*d j) • A i j := by
    rw [hD,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.real_smul,Complex.ofReal_mul,mul_right_comm]
  change hermitianMatrixReadout (D*A*Dᴴ) = _
  apply Prod.ext
  · funext i
    change ((D*A*Dᴴ) i i).re = _
    rw [h,Complex.smul_re,show A i i = (x.1 i:ℂ) from hermitianMatrixOfCoordinates_diag x i,
      Complex.ofReal_re]
    change (d i * d i) • x.1 i = (d i)^2*x.1 i
    rw [pow_two,smul_eq_mul]
  · funext a
    change (D*A*Dᴴ) a.1 a.2.val = _
    rw [h,show A a.1 a.2.val = x.2 a from hermitianMatrixOfCoordinates_above x a.2.property]

end NHBandPoisson
