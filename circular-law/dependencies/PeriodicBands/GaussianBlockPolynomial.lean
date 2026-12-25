module

public import PeriodicBands.GaussianAffineFeatures
public import EllipticLaw.Appendix.FrozenBlockPolynomials
public import EllipticLaw.Appendix.FutureAveragingGeometry

/-! # Actual multiaffine Gaussian block polynomials and logarithmic integrability after every fixed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {N : ℕ} {α : Type*} [Fintype α]

def gaussianBlockPolynomial (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) : ℂ :=
  finiteBlockPolynomial (fun _ => gaussianAffineFeature) S c a x

theorem gaussian_block_polynomial_measurable (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Measurable (gaussianBlockPolynomial k S c a) :=
  finiteBlockPolynomial_measurable _ (fun i j => (gaussianPolynomialBlockSystem (ι := Fin (k i))).measurable j) S c a

theorem gaussian_block_polynomial_log_integrable (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ) :
    Integrable (fun x => Real.log ‖gaussianBlockPolynomial k S c a x‖)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) :=
  finiteBlockPolynomial_log_integrable_total _ _ (fun _ => gaussianPolynomialBlockSystem) S c a

theorem gaussian_block_polynomial_prefix_log_integrable (k : Fin N → ℕ) (S : Finset (Fin N))
    (c : α → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (j : ℕ) (x : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    Integrable (fun y => Real.log ‖gaussianBlockPolynomial k S c a (fixedPrefix j x y)‖)
      (Measure.pi (fun i => stdGaussian (EuclideanSpace ℝ (Fin (k i))))) := by
  have hEq (y : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) : fixedPrefix j x y =
      freezeCoordinates (Finset.univ.filter (fun i : Fin N => i.val < j)) x y := by
    funext i
    simp only [fixedPrefix, freezeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hEq]
  exact finiteBlockPolynomial_frozen_log_integrable _ _ (fun _ => gaussianPolynomialBlockSystem) S _ c a x

end PeriodicBands
