module

public import NHBandPoisson.CircularGaussianMixedPolynomial

/-! Integration of a holomorphic polynomial against independent centered circular Gaussians. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private theorem integrable_ginibreGaussianPolynomialMonomial
    (σ : I → ℝ≥0) (d : I →₀ ℕ) (c : ℂ) :
    Integrable (fun x : I → ℂ ↦ c*∏ i, x i^(d i))
      (Measure.pi (fun i ↦ circularGaussian (σ i))) := by
  have h (i : I) : Integrable (fun z : ℂ ↦ z^(d i)) (circularGaussian (σ i)) := by
    simpa using integrable_circularGaussian_monomial (σ i) (d i) 0
  exact (Integrable.fintype_prod h).const_mul c

theorem integrable_ginibreGaussianPolynomial (σ : I → ℝ≥0) (p : MvPolynomial I ℂ) :
    Integrable (fun x ↦ MvPolynomial.eval x p) (Measure.pi (fun i ↦ circularGaussian (σ i))) := by
  classical
  conv in p => rw [p.as_sum]
  simp only [map_sum,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact integrable_finsetSum _ (fun d _ ↦ integrable_ginibreGaussianPolynomialMonomial σ d _)

theorem integral_ginibreGaussianPolynomial_eq_constant (σ : I → ℝ≥0) (p : MvPolynomial I ℂ) :
    (∫ x, MvPolynomial.eval x p ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      MvPolynomial.eval (fun _ ↦ 0) p := by
  classical
  conv in p => rw [p.as_sum]
  simp only [map_sum,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [integral_finsetSum _ (fun d _ ↦ integrable_ginibreGaussianPolynomialMonomial σ d _)]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul,integral_fintype_prod_eq_prod (fun i (z : ℂ) ↦ z^(d i))]
  simp only [RingHom.id_apply,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h (m : ℕ) : (∫ z : ℂ, z^m ∂circularGaussian (σ i))=(0:ℂ)^m := by
    cases m with
    | zero => simp
    | succ m => simpa using integral_circularGaussian_monomial (σ i) (m+1) 0
  exact h (d i)

end NHBandPoisson
