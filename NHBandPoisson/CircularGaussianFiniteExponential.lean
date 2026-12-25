module

public import NHBandPoisson.CircularGaussianMonomialMoments

/-! Gaussian averaging of finite exponentials in a complex algebra. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate NNReal

namespace NHBandPoisson

variable {A : Type*} [Ring A] [Algebra ℂ A]

def finiteAlgebraExponential (r : ℕ) (a : A) : A :=
  ∑ j ∈ Finset.range (r+1), ((j.factorial:ℂ)⁻¹) • a^j

def gaussianFiniteExponentialProduct (r : ℕ) (b c : A) (z : ℂ) : A :=
  finiteAlgebraExponential r (z • b) * finiteAlgebraExponential r (conj z • c)

theorem gaussianFiniteExponentialProduct_expansion (r : ℕ) (b c : A) (z : ℂ) :
    gaussianFiniteExponentialProduct r b c z =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) • (b^i*c^j) := by
  unfold gaussianFiniteExponentialProduct finiteAlgebraExponential
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_pow,smul_pow,smul_smul,smul_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,map_pow]
  congr 1
  ring

private theorem integral_circularGaussian_exponential_coefficient (σ : ℝ≥0) (i j : ℕ) (a : ℂ) :
    (∫ z : ℂ, (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) * a ∂circularGaussian σ) =
      if i = j then ((i.factorial:ℂ)⁻¹ * (2*(σ:ℝ):ℂ)^i) * a else 0 := by
  have hf (z : ℂ) :
      (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) * a =
        (a / ((i.factorial:ℂ)*(j.factorial:ℂ))) * (z^i * conj (z^j)) := by ring
  simp_rw [hf]
  rw [integral_const_mul,integral_circularGaussian_monomial]
  split_ifs with hij
  · subst j
    have h : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp
  · rw [mul_zero]

private theorem integrable_circularGaussian_exponential_coefficient (σ : ℝ≥0) (i j : ℕ) (a : ℂ) :
    Integrable (fun z : ℂ ↦ (z^i * conj (z^j)/((i.factorial:ℂ)*(j.factorial:ℂ))) * a)
      (circularGaussian σ) := by
  have hf (z : ℂ) :
      (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) * a =
        (a / ((i.factorial:ℂ)*(j.factorial:ℂ))) * (z^i * conj (z^j)) := by ring
  simp_rw [hf]
  exact (integrable_circularGaussian_monomial σ i j).const_mul _

theorem integral_circularGaussian_factorial_monomial (σ : ℝ≥0) (i j : ℕ) :
    (∫ z : ℂ, z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ)) ∂circularGaussian σ) =
      if i = j then (i.factorial:ℂ)⁻¹ * (2*(σ:ℝ):ℂ)^i else 0 := by
  simpa only [mul_one] using integral_circularGaussian_exponential_coefficient σ i j 1

theorem integrable_circularGaussian_factorial_monomial (σ : ℝ≥0) (i j : ℕ) :
    Integrable (fun z : ℂ ↦ z^i * conj (z^j)/((i.factorial:ℂ)*(j.factorial:ℂ))) (circularGaussian σ) := by
  simpa only [mul_one] using integrable_circularGaussian_exponential_coefficient σ i j 1

/-- The finite Gaussian averaging identity for two commuting coefficients.
The scalar functional extracts any desired coefficient without a topology on the algebra. -/
theorem integral_gaussianFiniteExponentialProduct (σ : ℝ≥0) (r : ℕ)
    (b c : A) (hbc : Commute b c) (ℓ : A →ₗ[ℂ] ℂ) :
    (∫ z : ℂ, ℓ (gaussianFiniteExponentialProduct r b c z) ∂circularGaussian σ) =
      ℓ (finiteAlgebraExponential r ((2*(σ:ℝ):ℂ) • (b*c))) := by
  let T (i j : ℕ) (z : ℂ) :=
    (z^i * conj (z^j) / ((i.factorial:ℂ)*(j.factorial:ℂ))) * ℓ (b^i*c^j)
  have hT (i j : ℕ) : Integrable (T i j) (circularGaussian σ) :=
    integrable_circularGaussian_exponential_coefficient σ i j _
  simp_rw [gaussianFiniteExponentialProduct_expansion,map_sum,map_smul,smul_eq_mul]
  change (∫ z, ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1), T i j z ∂circularGaussian σ) = _
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hT i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hT _ j)]
  have hEq (i : ℕ) (hi : i ∈ Finset.range (r+1)) :
      (∑ j ∈ Finset.range (r+1), ∫ z, T i j z ∂circularGaussian σ) =
        ((i.factorial:ℂ)⁻¹ * (2*(σ:ℝ):ℂ)^i) * ℓ (b^i*c^i) := by
    simp_rw [T,integral_circularGaussian_exponential_coefficient]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right hj.symm]
    · exact fun h ↦ (h hi).elim
  unfold finiteAlgebraExponential
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEq i hi,smul_pow,smul_smul,map_smul,smul_eq_mul,hbc.mul_pow]

end NHBandPoisson
