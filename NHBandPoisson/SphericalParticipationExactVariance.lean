module

public import NHBandPoisson.SphericalCoordinateMixedMoments
public import Mathlib.Probability.Moments.Variance

/-! Exact finite-width mean and variance of the normalized spherical
inverse participation ratio. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem memLp_normalizedBlockShareIPR_two (n : ℕ) :
    MemLp normalizedBlockShareIPR 2 (sphericalCoordinateShareLaw (n + 1)) := by
  refine MemLp.of_bound (measurable_normalizedBlockShareIPR (n + 1)).aestronglyMeasurable
    (((n : ℝ) + 1) ^ 2) ?_
  filter_upwards [ae_all_iff.mpr (fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j)] with u hu
  have hNN : 0 ≤ normalizedBlockShareIPR u :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg hNN, normalizedBlockShareIPR]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ _ : Fin (n + 1), (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦ pow_le_one₀ (hu j).1 (hu j).2)) (Nat.cast_nonneg _)
    _ = _ := by simp [pow_two]

theorem factorialCast_add_two (n : ℕ) :
    (((n + 2).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  simp only [show n + 2 = (n + 1).succ from rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

theorem factorialCast_add_four (n : ℕ) :
    (((n + 4).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) := by
  simp only [show n + 4 = (n + 3).succ from rfl, show n + 3 = (n + 2).succ from rfl,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

theorem integrable_sphericalCoordinateShareLaw_pow (n k : ℕ) (i : Fin (n + 1)) :
    Integrable (fun u ↦ (u i) ^ k) (sphericalCoordinateShareLaw (n + 1)) := by
  refine Integrable.of_bound ((measurable_pi_apply i).pow_const k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval i] with u hu
  rw [Real.norm_of_nonneg (pow_nonneg hu.1 _)]
  exact pow_le_one₀ hu.1 hu.2

theorem integral_normalizedBlockShareIPR (n : ℕ) :
    (∫ u, normalizedBlockShareIPR u ∂sphericalCoordinateShareLaw (n + 1)) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  simp_rw [normalizedBlockShareIPR]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_sphericalCoordinateShareLaw_pow n 2 i)]
  simp_rw [integral_sphericalCoordinateShareLaw_pow n 2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, factorialCast_add_two]
  norm_num
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  rw [factorialCast_add_two]
  ring

theorem integral_normalizedBlockShareIPR_sq (n : ℕ) :
    (∫ u, normalizedBlockShareIPR u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) =
      4 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 6) /
        (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  let R := (n.factorial : ℝ) / ((n + 4).factorial : ℝ)
  let I := Fin (n + 1)
  have hPoint (u : I → ℝ) : normalizedBlockShareIPR u ^ 2 =
      ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ i : I, ∑ j : I, (u i) ^ 2 * (u j) ^ 2 := by
    rw [normalizedBlockShareIPR, mul_pow, pow_two (∑ i : I, u i ^ 2), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hI (i j : I) : Integrable (fun u : I → ℝ ↦ (u i) ^ 2 * (u j) ^ 2)
      (sphericalCoordinateShareLaw (n + 1)) := by
    refine Integrable.of_bound (((measurable_pi_apply i).pow_const 2).mul
      ((measurable_pi_apply j).pow_const 2)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval i,
      ae_sphericalCoordinateShareLaw_mem_unitInterval j] with u hi hj
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hi.1 hi.2)).trans (pow_le_one₀ hj.1 hj.2)
  have hPair (i j : I) : (∫ u : I → ℝ, (u i) ^ 2 * (u j) ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) =
      R * 4 + if j = i then R * 20 else 0 := by
    by_cases h : j = i
    · subst j
      simp only [← pow_add]
      rw [show 2 + 2 = 4 from rfl, integral_sphericalCoordinateShareLaw_pow n 4]
      norm_num [R]
      ring
    · rw [ite_eq_right h, add_zero, integral_sphericalCoordinateShareLaw_pow_mul_pow n 2 2 (Ne.symm h)]
      norm_num [R]
      ring
  simp_rw [hPoint]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  have hSum (i : I) : (∫ u : I → ℝ, ∑ j : I, (u i) ^ 2 * (u j) ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) =
      ∑ j : I, ∫ u : I → ℝ, (u i) ^ 2 * (u j) ^ 2 ∂sphericalCoordinateShareLaw (n + 1) :=
    integral_finsetSum _ (fun j _ ↦ hI i j)
  simp only [hSum, hPair, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [R, I]
  simp only [Fintype.card_fin]
  rw [factorialCast_add_four]
  push_cast
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
  have h₄ : (n : ℝ) + 4 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

theorem variance_normalizedBlockShareIPR (n : ℕ) :
    variance normalizedBlockShareIPR (sphericalCoordinateShareLaw (n + 1)) =
      4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
        (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  rw [variance_eq_sub (memLp_normalizedBlockShareIPR_two n)]
  change (∫ u, normalizedBlockShareIPR u ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) -
    (∫ u, normalizedBlockShareIPR u ∂sphericalCoordinateShareLaw (n + 1)) ^ 2 = _
  rw [integral_normalizedBlockShareIPR_sq, integral_normalizedBlockShareIPR]
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
  have h₄ : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  ring

end NHBandPoisson
