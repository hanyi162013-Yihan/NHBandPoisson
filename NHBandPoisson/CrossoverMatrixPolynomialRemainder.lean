module

public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic

/-! Matrix-valued polynomial evaluation preserves multiplication
and turns vanishing initial coefficients into a norm remainder. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverMatrixPolynomialEval (t : ℂ) : Polynomial M →ₐ[ℂ] M :=
  (Polynomial.aeval t).mapMatrix.comp matPolyEquiv.symm.toAlgHom

theorem crossoverMatrixPolynomialEval_monomial (t : ℂ) (n : ℕ) (A : M) :
    crossoverMatrixPolynomialEval t (monomial n A) = t ^ n • A := by
  ext i j
  have h : matPolyEquiv.symm (monomial n A) i j = monomial n (A i j) := by
    ext d
    rw [matPolyEquiv_symm_apply_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split <;> simp
  change (matPolyEquiv.symm (monomial n A) i j).eval t = (t ^ n • A) i j
  rw [h, Polynomial.eval_monomial, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem continuous_crossoverMatrixPolynomialEval (P : Polynomial M) :
    Continuous (fun t : ℂ ↦ crossoverMatrixPolynomialEval t P) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun t : ℂ ↦ (matPolyEquiv.symm P i j).eval t)
  exact Polynomial.continuous _

theorem isBigO_crossoverMatrixPolynomialEval_of_coeff_zero
    (P : Polynomial M) (n : ℕ) (h : ∀ i < n, P.coeff i = 0) :
    (fun t : ℝ ↦ crossoverMatrixPolynomialEval (t : ℂ) P) =O[𝓝 0]
      (fun t : ℝ ↦ (t : ℂ) ^ n) := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr h
  have hCont : Continuous (fun t : ℝ ↦ crossoverMatrixPolynomialEval (t : ℂ) Q) :=
    (continuous_crossoverMatrixPolynomialEval Q).comp Complex.continuous_ofReal
  have hScale := (isBigO_refl (fun t : ℝ ↦ (t : ℂ) ^ n) (𝓝 (0 : ℝ))).smul
    (hCont.continuousAt.isBigO :
      (fun t : ℝ ↦ crossoverMatrixPolynomialEval (t : ℂ) Q) =O[𝓝 0] (fun _ ↦ (1 : ℂ)))
  have he (t : ℝ) : crossoverMatrixPolynomialEval (t : ℂ) P =
      (t : ℂ) ^ n • crossoverMatrixPolynomialEval (t : ℂ) Q := by
    rw [hQ, map_mul, map_pow, ← Polynomial.monomial_one_one_eq_X,
      crossoverMatrixPolynomialEval_monomial, pow_one, smul_pow, one_pow, Matrix.smul_mul,
      Matrix.one_mul]
  simpa only [he, smul_eq_mul, mul_one] using hScale

theorem isBigO_crossoverMatrixPolynomialEval_sub_of_coeff_eq
    (P Q : Polynomial M) (n : ℕ) (h : ∀ i < n, P.coeff i = Q.coeff i) :
    (fun t : ℝ ↦ crossoverMatrixPolynomialEval (t : ℂ) P -
      crossoverMatrixPolynomialEval (t : ℂ) Q) =O[𝓝 0] (fun t : ℝ ↦ (t : ℂ) ^ n) := by
  have hZero (i : ℕ) (hi : i < n) : (P - Q).coeff i = 0 := by
    rw [Polynomial.coeff_sub, h i hi, sub_self]
  simpa only [map_sub] using isBigO_crossoverMatrixPolynomialEval_of_coeff_zero (P - Q) n hZero

end NHBandPoisson
