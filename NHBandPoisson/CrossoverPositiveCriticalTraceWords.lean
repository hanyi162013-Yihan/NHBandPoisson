module

public import NHBandPoisson.CrossoverFrameChartActionRemainder
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Module.Rat

/-! The critical positive chart coefficients in degrees three and four
are evaluations of a rank-independent rational polynomial in the
diagonal, shear and conjugate shear letters of the two neighboring sites. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace NHBandPoisson

abbrev CrossoverPositiveWord := FreeMonoid (Fin 6)

abbrev CrossoverPositiveWordAlgebra := MonoidAlgebra ℚ CrossoverPositiveWord

local notation "A" => CrossoverPositiveWordAlgebra
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates k

def crossoverPositiveWordLetter (i : Fin 6) : A :=
  MonoidAlgebra.of ℚ CrossoverPositiveWord (FreeMonoid.of i)

def crossoverPositiveFrameWordLetters {k : ℕ} (x y : X[k]) : Fin 6→M[k] :=
  ![Matrix.diagonal (fun i ↦ ((x.1 i/2:ℝ):ℂ)), ginibreFrameShear x, (ginibreFrameShear x)ᴴ,
    Matrix.diagonal (fun i ↦ ((y.1 i/2:ℝ):ℂ)), ginibreFrameShear y, (ginibreFrameShear y)ᴴ]

def crossoverPositiveWordEvaluation {k : ℕ} (x y : X[k]) : A→ₐ[ℚ] M[k] :=
  MonoidAlgebra.lift ℚ M[k] CrossoverPositiveWord (FreeMonoid.lift (crossoverPositiveFrameWordLetters x y))

theorem crossoverPositiveWordEvaluation_letter {k : ℕ} (x y : X[k]) (i : Fin 6) :
    crossoverPositiveWordEvaluation x y (crossoverPositiveWordLetter i)=crossoverPositiveFrameWordLetters x y i := by
  simp [crossoverPositiveWordEvaluation,crossoverPositiveWordLetter]

def crossoverPositiveWordExp (D : A) : Polynomial A :=
  ∑ j∈Finset.range 5,monomial j (((j.factorial:ℚ)⁻¹) • D^j)

def crossoverPositiveWordNeumann (S : A) : Polynomial A :=
  1-monomial 1 S+monomial 2 (S^2)-monomial 3 (S^3)+monomial 4 (S^4)

def crossoverPositiveCriticalGramWordPolynomial : Polynomial A :=
  let D := crossoverPositiveWordExp (-crossoverPositiveWordLetter 0)
  let E := crossoverPositiveWordExp (crossoverPositiveWordLetter 3)
  let L := 1+monomial 1 (-crossoverPositiveWordLetter 1)
  let R := 1+monomial 1 (-crossoverPositiveWordLetter 2)
  let B := crossoverPositiveWordNeumann (-crossoverPositiveWordLetter 4)
  let C := crossoverPositiveWordNeumann (-crossoverPositiveWordLetter 5)
  (1/3:ℚ) • ((D*L)*(R*D)+1+(B*E)*(E*C))-1

def crossoverPositiveCriticalActionWordPolynomial : Polynomial A :=
  let P := crossoverPositiveCriticalGramWordPolynomial
  P+(-1/2:ℚ) • P^2+(1/3:ℚ) • P^3+(-1/4:ℚ) • P^4

private theorem map_rat_smul_positiveWordPolynomial {k : ℕ} (F : A→ₐ[ℚ] M[k])
    (r : ℚ) (P : Polynomial A) :
    (r • P).map F.toRingHom=(r:ℂ) • P.map F.toRingHom := by
  ext j
  simp only [Polynomial.coeff_map,Polynomial.coeff_smul,AlgHom.toRingHom_eq_coe,RingHom.coe_coe, map_smul]
  exact (Rat.cast_smul_eq_qsmul ℂ _ _).symm

private theorem map_crossoverPositiveWordExp {k : ℕ}
    (F : A→ₐ[ℚ] M[k]) (D : A) (r : Fin k→ℝ)
    (h : F D=Matrix.diagonal (fun i ↦ (r i:ℂ))) :
    (crossoverPositiveWordExp D).map F.toRingHom=crossoverDiagonalExponentialPolynomial r := by
  unfold crossoverPositiveWordExp crossoverDiagonalExponentialPolynomial
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_monomial]
  congr 1
  change F (((j.factorial:ℚ)⁻¹) • D^j)=_
  rw [map_smul,map_pow,h,← Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast,
    Matrix.diagonal_pow,← Matrix.diagonal_smul]
  congr 1
  funext i
  simp [Pi.smul_apply,div_eq_mul_inv,mul_comm]

private theorem map_crossoverPositiveWordNeumann {k : ℕ} (F : A→ₐ[ℚ] M[k]) (S : A) :
    (crossoverPositiveWordNeumann S).map F.toRingHom=crossoverPositiveNeumannPolynomial (F S) := by
  simp only [crossoverPositiveWordNeumann,crossoverPositiveNeumannPolynomial,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_monomial,map_pow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]

set_option maxHeartbeats 6000000 in
theorem map_crossoverPositiveCriticalGramWordPolynomial {k : ℕ} (x y : X[k]) :
    crossoverPositiveCriticalGramWordPolynomial.map (crossoverPositiveWordEvaluation x y).toRingHom=
      crossoverFrameChartGramPolynomial x y := by
  let F := crossoverPositiveWordEvaluation x y
  have hD : F (-crossoverPositiveWordLetter 0)=
      Matrix.diagonal (fun i ↦ ((-(x.1 i/2):ℝ):ℂ)) := by
    rw [map_neg,crossoverPositiveWordEvaluation_letter]
    simp [crossoverPositiveFrameWordLetters,Matrix.diagonal_neg]
  have hE : F (crossoverPositiveWordLetter 3)=
      Matrix.diagonal (fun i ↦ ((y.1 i/2:ℝ):ℂ)) := by
    rw [crossoverPositiveWordEvaluation_letter]
    rfl
  have hLetter (i : Fin 6) : F (crossoverPositiveWordLetter i)=crossoverPositiveFrameWordLetters x y i :=
    crossoverPositiveWordEvaluation_letter x y i
  change crossoverPositiveCriticalGramWordPolynomial.map F.toRingHom=_
  unfold crossoverPositiveCriticalGramWordPolynomial crossoverFrameChartGramPolynomial
    crossoverFrameTriangularInversePolynomial crossoverFrameTriangularInverseAdjointPolynomial
    crossoverFrameTriangularPolynomial crossoverFrameTriangularAdjointPolynomial
  simp only [Polynomial.map_sub,map_rat_smul_positiveWordPolynomial,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_monomial,map_crossoverPositiveWordExp F _ _ hD,
    map_crossoverPositiveWordExp F _ _ hE,map_crossoverPositiveWordNeumann]
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_neg,hLetter,crossoverPositiveFrameWordLetters]
  norm_num
  rfl

theorem map_crossoverPositiveCriticalActionWordPolynomial {k : ℕ} (x y : X[k]) :
    crossoverPositiveCriticalActionWordPolynomial.map (crossoverPositiveWordEvaluation x y).toRingHom=
      crossoverAngularTracePolynomial 0 (crossoverFrameChartGramPolynomial x y) := by
  unfold crossoverPositiveCriticalActionWordPolynomial crossoverAngularTracePolynomial
  simp only [Polynomial.map_add,Polynomial.map_pow,map_rat_smul_positiveWordPolynomial,
    map_crossoverPositiveCriticalGramWordPolynomial]
  norm_num

theorem trace_coeff_crossoverFrameChartActionPolynomial_critical_wordEvaluation {k : ℕ}
    (x y : X[k]) (j : ℕ) (hj : j≠1) :
    ((crossoverFrameChartActionPolynomial 0 x y).coeff j).trace=
      (crossoverPositiveWordEvaluation x y (crossoverPositiveCriticalActionWordPolynomial.coeff j)).trace := by
  unfold crossoverFrameChartActionPolynomial
  rw [Polynomial.coeff_add,Polynomial.coeff_monomial,ite_eq_right (Ne.symm hj),add_zero,
    ← map_crossoverPositiveCriticalActionWordPolynomial,Polynomial.coeff_map]
  rfl

end NHBandPoisson
