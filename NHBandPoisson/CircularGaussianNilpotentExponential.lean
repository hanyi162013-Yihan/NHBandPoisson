module

public import NHBandPoisson.CircularGaussianFiniteExponential
public import Mathlib.RingTheory.Nilpotent.Exp

/-! Averaging the exponential of commuting nilpotent coefficients. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {A : Type*} [Ring A] [Algebra ℂ A] [Module ℚ A] [IsScalarTower ℚ ℂ A]

theorem finiteAlgebraExponential_eq_nilpotentExp (r : ℕ) (a : A) (ha : a^(r+1) = 0) :
    finiteAlgebraExponential r a = IsNilpotent.exp a := by
  rw [IsNilpotent.exp_eq_sum ha]
  unfold finiteAlgebraExponential
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Rat.cast_inv,Rat.cast_natCast] using
    (Rat.cast_smul_eq_qsmul ℂ ((i.factorial:ℚ)⁻¹) (a^i))

theorem gaussianFiniteExponentialProduct_eq_nilpotentExp (r : ℕ) (b c : A)
    (hbc : Commute b c) (hb : b^(r+1) = 0) (hc : c^(r+1) = 0) (z : ℂ) :
    gaussianFiniteExponentialProduct r b c z = IsNilpotent.exp (z • b + conj z • c) := by
  have hB : (z • b)^(r+1) = 0 := by rw [smul_pow,hb,smul_zero]
  have hC : (conj z • c)^(r+1) = 0 := by rw [smul_pow,hc,smul_zero]
  unfold gaussianFiniteExponentialProduct
  rw [finiteAlgebraExponential_eq_nilpotentExp _ _ hB,
    finiteAlgebraExponential_eq_nilpotentExp _ _ hC]
  exact (IsNilpotent.exp_add_of_commute ((hbc.smul_left z).smul_right (conj z))
    ⟨r+1,hB⟩ ⟨r+1,hC⟩).symm

/-- The Gaussian contraction identity for the nilpotent exponential in Section 10.2. -/
theorem integral_circularGaussian_nilpotentExp (σ : ℝ≥0) (b c : A)
    (hbc : Commute b c) (hb : IsNilpotent b) (hc : IsNilpotent c) (ℓ : A →ₗ[ℂ] ℂ) :
    (∫ z : ℂ, ℓ (IsNilpotent.exp (z • b + conj z • c)) ∂circularGaussian σ) =
      ℓ (IsNilpotent.exp ((2*(σ:ℝ):ℂ) • (b*c))) := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hc
  let r := max i j
  have hB : b^(r+1) = 0 := pow_eq_zero_of_le ((le_max_left i j).trans (Nat.le_succ r)) hi
  have hC : c^(r+1) = 0 := pow_eq_zero_of_le ((le_max_right i j).trans (Nat.le_succ r)) hj
  have hBC : (((2*(σ:ℝ):ℂ) • (b*c)))^(r+1) = 0 := by
    rw [smul_pow,hbc.mul_pow,hB,zero_mul,smul_zero]
  simp_rw [← gaussianFiniteExponentialProduct_eq_nilpotentExp r b c hbc hB hC]
  rw [integral_gaussianFiniteExponentialProduct σ r b c hbc,finiteAlgebraExponential_eq_nilpotentExp _ _ hBC]

end NHBandPoisson
