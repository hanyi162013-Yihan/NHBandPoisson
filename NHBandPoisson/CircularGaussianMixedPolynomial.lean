module

public import NHBandPoisson.CircularGaussianMonomialMoments
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Finite polynomial combinations of independent circular Gaussians and their conjugates are integrable. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def circularGaussianMixedCoordinates (e : I ≃ I) (x : I → ℂ) : Bool × I → ℂ :=
  fun p ↦ if p.1 then x p.2 else conj (x (e p.2))

private theorem mixedPolynomial_monomial_product (e : I ≃ I) (x : I → ℂ)
    (d : (Bool × I) →₀ ℕ) :
    d.prod (fun p a ↦ (circularGaussianMixedCoordinates e x p)^a) =
      ∏ i, x i^(d (true,i)) * conj (x i)^(d (false,e.symm i)) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [circularGaussianMixedCoordinates,Bool.false_eq_true,ite_false,ite_true]
  have h :
      (∏ i, conj (x (e i))^(d (false,i))) =
        ∏ i, conj (x i)^(d (false,e.symm i)) := by
    simpa only [e.apply_symm_apply] using
      (e.symm.prod_comp (fun i ↦ conj (x (e i))^(d (false,i)))).symm
  rw [h,Finset.prod_mul_distrib]

/-- Polynomial evaluation in the Gaussian variables and their conjugates has a finite first moment. -/
theorem integrable_circularGaussianMixedPolynomial
    (σ : I → ℝ≥0) (e : I ≃ I) (p : MvPolynomial (Bool × I) ℂ) :
    Integrable (fun x ↦ MvPolynomial.eval (circularGaussianMixedCoordinates e x) p)
      (Measure.pi (fun i ↦ circularGaussian (σ i))) := by
  classical
  conv in p => rw [p.as_sum]
  simp only [map_sum,MvPolynomial.eval_monomial,mixedPolynomial_monomial_product]
  apply integrable_finsetSum
  intro d _
  simpa only [map_pow] using (Integrable.fintype_prod (fun i ↦ integrable_circularGaussian_monomial
    (σ i) (d (true,i)) (d (false,e.symm i)))).const_mul (p.coeff d)

end NHBandPoisson
