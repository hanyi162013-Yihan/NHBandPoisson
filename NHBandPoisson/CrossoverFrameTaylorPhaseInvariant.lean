module

public import NHBandPoisson.CrossoverFramePhaseConjugation

/-! Every Taylor coefficient of the actual logarithmic frame action
is invariant under a common diagonal phase twist of its adjacent inputs. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k

private theorem map_crossoverFramePhaseConjugation_smul
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (c : ℂ) (P : Polynomial M) :
    (c • P).map (crossoverFramePhaseConjugation u hu) =
      c • P.map (crossoverFramePhaseConjugation u hu) := by
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_smul, crossoverFramePhaseConjugation_smul]

private theorem map_crossoverDiagonalExponentialPolynomial_phase
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (r : I → ℝ) :
    (crossoverDiagonalExponentialPolynomial r).map (crossoverFramePhaseConjugation u hu) =
      crossoverDiagonalExponentialPolynomial r := by
  let F := Polynomial.mapRingHom (crossoverFramePhaseConjugation u hu)
  change F (crossoverDiagonalExponentialPolynomial r) = _
  unfold crossoverDiagonalExponentialPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [F, Polynomial.coe_mapRingHom, Polynomial.map_monomial, crossoverFramePhaseConjugation_diagonal]

private theorem map_crossoverPositiveNeumannPolynomial_phase
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (A : M) :
    (crossoverPositiveNeumannPolynomial A).map (crossoverFramePhaseConjugation u hu) =
      crossoverPositiveNeumannPolynomial (crossoverFramePhaseConjugation u hu A) := by
  simp only [crossoverPositiveNeumannPolynomial, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_monomial, map_pow]

theorem map_crossoverFrameChartGramPolynomial_phaseTwist
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (x y : X) :
    (crossoverFrameChartGramPolynomial x y).map (crossoverFramePhaseConjugation u hu) =
      crossoverFrameChartGramPolynomial (crossoverFramePhaseTwist u x) (crossoverFramePhaseTwist u y) := by
  simp only [crossoverFrameChartGramPolynomial, crossoverFrameTriangularPolynomial,
    crossoverFrameTriangularInversePolynomial, crossoverFrameTriangularAdjointPolynomial,
    crossoverFrameTriangularInverseAdjointPolynomial, Polynomial.map_sub, Polynomial.map_one,
    map_crossoverFramePhaseConjugation_smul, Polynomial.map_add, Polynomial.map_mul,
    map_crossoverDiagonalExponentialPolynomial_phase, map_crossoverPositiveNeumannPolynomial_phase,
    Polynomial.map_neg, Polynomial.map_monomial, map_neg, crossoverFramePhaseConjugation_adjoint,
    ginibreFrameShear_phaseTwist u hu]
  rfl

theorem map_crossoverFrameChartActionPolynomial_phaseTwist
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (q : ℝ) (x y : X) :
    (crossoverFrameChartActionPolynomial q x y).map (crossoverFramePhaseConjugation u hu) =
      crossoverFrameChartActionPolynomial q (crossoverFramePhaseTwist u x) (crossoverFramePhaseTwist u y) := by
  simp only [crossoverFrameChartActionPolynomial, crossoverAngularTracePolynomial,
    Polynomial.map_add, Polynomial.map_monomial, crossoverFramePhaseConjugation_diagonal,
    map_crossoverFramePhaseConjugation_smul, Polynomial.map_pow,
    map_crossoverFrameChartGramPolynomial_phaseTwist]
  rfl

theorem trace_re_coeff_crossoverFrameChartActionPolynomial_phaseTwist
    (u : I → ℂ) (hu : ∀ i, u i * conj (u i) = 1) (q : ℝ) (x y : X) (j : ℕ) :
    ((crossoverFrameChartActionPolynomial q (crossoverFramePhaseTwist u x)
      (crossoverFramePhaseTwist u y)).coeff j).trace.re =
      ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re := by
  rw [← map_crossoverFrameChartActionPolynomial_phaseTwist u hu, Polynomial.coeff_map,
    crossoverFramePhaseConjugation_trace]

end NHBandPoisson
