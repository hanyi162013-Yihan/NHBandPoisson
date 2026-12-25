module

public import NHBandPoisson.IndependentAlgebraProductAveraging
public import NHBandPoisson.CircularGaussianNilpotentExponential

/-! Joint Gaussian contraction of independent finite circular channels. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem gaussianFiniteExponentialProduct_expansion_fin (r : ℕ) (b c : A) (z : ℂ) :
    gaussianFiniteExponentialProduct r b c z =
      ∑ p : Fin (r+1) × Fin (r+1),
        (z^p.1.val * conj (z^p.2.val) / ((p.1.val.factorial:ℂ)*(p.2.val.factorial:ℂ))) •
          (b^p.1.val*c^p.2.val) := by
  rw [gaussianFiniteExponentialProduct_expansion,Fintype.sum_prod_type]
  let F (i j : ℕ) := (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) • (b^i*c^j)
  change (∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1), F i j) =
    ∑ i : Fin (r+1), ∑ j : Fin (r+1), F i.val j.val
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∑ j : Fin (r+1), F i j.val)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (F i)]

private theorem gaussianFiniteExponential_averaged_coefficients (σ : ℝ≥0) (r : ℕ)
    (b c : A) (hbc : Commute b c) :
    (∑ p : Fin (r+1) × Fin (r+1),
      (∫ z : ℂ, z^p.1.val * conj (z^p.2.val) / ((p.1.val.factorial:ℂ)*(p.2.val.factorial:ℂ))
        ∂circularGaussian σ) • (b^p.1.val*c^p.2.val)) =
      finiteAlgebraExponential r ((2*(σ:ℝ):ℂ) • (b*c)) := by
  unfold finiteAlgebraExponential
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j.factorial:ℂ)⁻¹) • ((2*(σ:ℝ):ℂ) • (b*c))^j)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [integral_circularGaussian_factorial_monomial]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,smul_pow,smul_smul,hbc.mul_pow]
  · intro j _ hj
    rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)),zero_smul]
  · simp

theorem integral_orderedAlgebraProduct_gaussianFiniteExponential {n : ℕ} (r : ℕ)
    (σ : Fin n → ℝ≥0) (b c : Fin n → A) (hbc : ∀ i, Commute (b i) (c i))
    (ℓ : A →ₗ[ℂ] ℂ) :
    (∫ z : Fin n → ℂ, ℓ (orderedAlgebraProduct (fun i ↦ gaussianFiniteExponentialProduct r (b i) (c i) (z i)))
        ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      ℓ (orderedAlgebraProduct (fun i ↦
        finiteAlgebraExponential r ((2*(σ i:ℝ):ℂ) • (b i*c i)))) := by
  let I := Fin (r+1) × Fin (r+1)
  let f (_ : Fin n) (p : I) (z : ℂ) :=
    z^p.1.val * conj (z^p.2.val) / ((p.1.val.factorial:ℂ)*(p.2.val.factorial:ℂ))
  let a (i : Fin n) (p : I) := (b i)^p.1.val*(c i)^p.2.val
  have hf (i : Fin n) (p : I) : Integrable (f i p) (circularGaussian (σ i)) :=
    integrable_circularGaussian_factorial_monomial (σ i) _ _
  simp_rw [gaussianFiniteExponentialProduct_expansion_fin]
  change (∫ z : Fin n → ℂ, ℓ (orderedAlgebraProduct (fun i ↦ ∑ p, f i p (z i) • a i p))
      ∂Measure.pi (fun i ↦ circularGaussian (σ i))) = _
  rw [integral_orderedAlgebraProduct_sum_smul _ f hf a ℓ]
  have h (i : Fin n) : (∑ p, (∫ z, f i p z ∂circularGaussian (σ i)) • a i p) =
      finiteAlgebraExponential r ((2*(σ i:ℝ):ℂ) • (b i*c i)) :=
    gaussianFiniteExponential_averaged_coefficients (σ i) r (b i) (c i) (hbc i)
  simp_rw [h]

end NHBandPoisson
