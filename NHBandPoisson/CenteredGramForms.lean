module

public import NHBandPoisson.WeightedDifferenceMoment

/-! Positive pairwise Gram forms for a weighted centered covariance. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I]

private theorem weighted_pair_expansion (p F G : I → ℂ) (hp : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * ((F i - F j) * (G i - G j))) =
      2 * ((∑ i, p i * (F i * G i)) - (∑ i, p i * F i) * (∑ i, p i * G i)) := by
  have h (i j : I) : p i * p j * ((F i - F j) * (G i - G j)) =
    (p i * (F i * G i)) * p j - (p i * F i) * (p j * G j) -
      (p i * G i) * (p j * F j) + p i * (p j * (F j * G j)) := by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hp, mul_one, one_mul]
  ring

/-- The centered covariance is the positive sum of all pairwise differences. -/
theorem weightedDifferenceMoment_eq_pairwise (p : I → ℝ) (u : I → J → ℂ)
    (hp : ∑ i, p i = 1) :
    weightedDifferenceMoment p u (-1) =
      ∑ i, ∑ j, ((1 / 2 : ℝ) * p i * p j) • Matrix.vecMulVec (u i - u j) (star (u i - u j)) := by
  have hpc : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hp
  ext c l
  simp only [weightedDifferenceMoment, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Complex.real_smul, Pi.sub_apply, Pi.star_apply, Complex.star_def,
    weightedVectorMean, amplitudeMean, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    ← sub_eq_add_neg, map_sub, map_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  have h (i j : I) :
      (((1 / 2 : ℝ) : ℂ) * (p i : ℂ) * (p j : ℂ)) *
        ((u i c - u j c) * (conj (u i l) - conj (u j l))) =
      ((1 / 2 : ℝ) : ℂ) * ((p i : ℂ) * (p j : ℂ) *
        ((u i c - u j c) * (conj (u i l) - conj (u j l)))) := by ring
  simp_rw [h, ← Finset.mul_sum, weighted_pair_expansion (fun i ↦ (p i : ℂ)) _ _ hpc]
  push_cast
  ring

theorem weightedVectorMean_complex_smul (p : I → ℝ) (u : I → J → ℂ) (z : ℂ) :
    weightedVectorMean p (fun i ↦ z • u i) = z • weightedVectorMean p u := by
  funext j
  simp only [weightedVectorMean, amplitudeMean, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype I] in
/-- Scaling a Gram vector scales its outer product by its squared modulus. -/
theorem vecMulVec_complex_smul_star (z : ℂ) (u : J → ℂ) :
    Matrix.vecMulVec (z • u) (star (z • u)) =
      ‖z‖ ^ 2 • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.real_smul, map_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- A common complex scaling multiplies the centered covariance by its
squared modulus. -/
theorem weightedDifferenceMoment_complex_smul (p : I → ℝ) (u : I → J → ℂ) (z : ℂ) :
    weightedDifferenceMoment p (fun i ↦ z • u i) (-1) =
      ‖z‖ ^ 2 • weightedDifferenceMoment p u (-1) := by
  simp only [weightedDifferenceMoment, weightedVectorMean_complex_smul,
    vecMulVec_complex_smul_star, smul_add, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ smul_comm (p i) (‖z‖ ^ 2) _
  · exact smul_comm _ _ _

end NHBandPoisson
