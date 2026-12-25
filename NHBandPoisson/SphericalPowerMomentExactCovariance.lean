module

public import NHBandPoisson.SphericalPowerMomentFluctuations
public import NHBandPoisson.SphericalParticipationExactVariance

/-! Exact means and cross moments of normalized power sums of complex
spherical shares, including every nonnegative integer power. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

def sphericalPowerMomentFactor (n k : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ k) * ((n.factorial : ℝ) / ((n + k).factorial : ℝ))

def sphericalPowerMomentMean (n k : ℕ) : ℝ :=
  (k.factorial : ℝ) * sphericalPowerMomentFactor n k

theorem sphericalPowerMoment_eq_scaled_sum (n k : ℕ) (u : Fin (n + 1) → ℝ) :
    sphericalPowerMoment k u =
      ((((n + 1 : ℕ) : ℝ) ^ k) / ((n + 1 : ℕ) : ℝ)) * ∑ i, (u i) ^ k := by
  unfold sphericalPowerMoment powerAverage
  simp only [mul_pow, ← Finset.mul_sum]
  ring

theorem integrable_sphericalPowerMoment (n k : ℕ) :
    Integrable (sphericalPowerMoment (W := n + 1) k) (sphericalCoordinateShareLaw (n + 1)) := by
  rw [show sphericalPowerMoment (W := n + 1) k = _ from funext (sphericalPowerMoment_eq_scaled_sum n k)]
  exact (integrable_finsetSum _ (fun i _ ↦ integrable_sphericalCoordinateShareLaw_pow n k i)).const_mul _

theorem integral_sphericalPowerMoment (n k : ℕ) :
    (∫ u, sphericalPowerMoment k u ∂sphericalCoordinateShareLaw (n + 1)) = sphericalPowerMomentMean n k := by
  simp_rw [sphericalPowerMoment_eq_scaled_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_sphericalCoordinateShareLaw_pow n k i)]
  simp only [integral_sphericalCoordinateShareLaw_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sphericalPowerMomentMean, sphericalPowerMomentFactor]
  have hW : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem integrable_sphericalCoordinateShareLaw_pow_mul_pow (n k l : ℕ) (i j : Fin (n + 1)) :
    Integrable (fun u ↦ (u i) ^ k * (u j) ^ l) (sphericalCoordinateShareLaw (n + 1)) := by
  refine Integrable.of_bound (((measurable_pi_apply i).pow_const k).mul
    ((measurable_pi_apply j).pow_const l)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval i,
    ae_sphericalCoordinateShareLaw_mem_unitInterval j] with u hi hj
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hi.1 _) (pow_nonneg hj.1 _))]
  exact (mul_le_of_le_one_left (pow_nonneg hj.1 _) (pow_le_one₀ hi.1 hi.2)).trans (pow_le_one₀ hj.1 hj.2)

theorem sphericalPowerMoment_mul_eq_scaled_sum (n k l : ℕ) (u : Fin (n + 1) → ℝ) :
    sphericalPowerMoment k u * sphericalPowerMoment l u =
      ((((n + 1 : ℕ) : ℝ) ^ (k + l)) / ((n + 1 : ℕ) : ℝ) ^ 2) *
        ∑ i, ∑ j, (u i) ^ k * (u j) ^ l := by
  simp only [sphericalPowerMoment_eq_scaled_sum, pow_add,
    pow_two ((n + 1 : ℕ) : ℝ), ← div_mul_div_comm]
  have h : (∑ i, (u i) ^ k) * ∑ j, (u j) ^ l = ∑ i, ∑ j, (u i) ^ k * (u j) ^ l := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [← h]
  ring

theorem integrable_sphericalPowerMoment_mul (n k l : ℕ) :
    Integrable (fun u ↦ sphericalPowerMoment k u * sphericalPowerMoment l u)
      (sphericalCoordinateShareLaw (n + 1)) := by
  simp_rw [sphericalPowerMoment_mul_eq_scaled_sum]
  exact (integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
    integrable_sphericalCoordinateShareLaw_pow_mul_pow n k l i j))).const_mul _

theorem integral_sphericalPowerMoment_mul (n k l : ℕ) :
    (∫ u, sphericalPowerMoment k u * sphericalPowerMoment l u ∂sphericalCoordinateShareLaw (n + 1)) =
      sphericalPowerMomentFactor n (k + l) *
        ((k.factorial : ℝ) * (l.factorial : ℝ) +
          (((k + l).factorial : ℝ) - (k.factorial : ℝ) * (l.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
  let R := (n.factorial : ℝ) / ((n + (k + l)).factorial : ℝ)
  let A := (k.factorial : ℝ) * (l.factorial : ℝ)
  let B := ((k + l).factorial : ℝ)
  have hPair (i j : Fin (n + 1)) : (∫ u : Fin (n + 1) → ℝ, (u i) ^ k * (u j) ^ l ∂sphericalCoordinateShareLaw (n + 1)) =
      A * R + if j = i then (B - A) * R else 0 := by
    by_cases h : j = i
    · subst j
      simp_rw [← pow_add, integral_sphericalCoordinateShareLaw_pow n (k + l)]
      simp only [ite_true]
      change B * R = A * R + (B - A) * R
      ring
    · rw [ite_eq_right h, add_zero, integral_sphericalCoordinateShareLaw_pow_mul_pow n k l (Ne.symm h)]
  simp_rw [sphericalPowerMoment_mul_eq_scaled_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
    integrable_sphericalCoordinateShareLaw_pow_mul_pow n k l i j))]
  have hSum (i : Fin (n + 1)) : (∫ u : Fin (n + 1) → ℝ, ∑ j : Fin (n + 1), (u i) ^ k * (u j) ^ l ∂sphericalCoordinateShareLaw (n + 1)) =
      ∑ j : Fin (n + 1), ∫ u : Fin (n + 1) → ℝ, (u i) ^ k * (u j) ^ l ∂sphericalCoordinateShareLaw (n + 1) :=
    integral_finsetSum _ (fun j _ ↦ integrable_sphericalCoordinateShareLaw_pow_mul_pow n k l i j)
  simp only [hSum, hPair, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (((n + 1 : ℕ) : ℝ) ^ (k + l) / ((n + 1 : ℕ) : ℝ) ^ 2) *
    (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (A * R)) + ((n + 1 : ℕ) : ℝ) * ((B - A) * R)) =
      (((n + 1 : ℕ) : ℝ) ^ (k + l) * R) * (A + (B - A) / ((n + 1 : ℕ) : ℝ))
  have hW : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem memLp_sphericalPowerMoment_two (n k : ℕ) :
    MemLp (sphericalPowerMoment (W := n + 1) k) 2 (sphericalCoordinateShareLaw (n + 1)) := by
  apply (memLp_two_iff_integrable_sq
    (continuous_sphericalPowerMoment (n + 1) k).aestronglyMeasurable).2
  simpa only [pow_two] using integrable_sphericalPowerMoment_mul n k k

theorem covariance_sphericalPowerMoment (n k l : ℕ) :
    cov[sphericalPowerMoment k, sphericalPowerMoment l; sphericalCoordinateShareLaw (n + 1)] =
      sphericalPowerMomentFactor n (k + l) *
        ((k.factorial : ℝ) * (l.factorial : ℝ) +
          (((k + l).factorial : ℝ) - (k.factorial : ℝ) * (l.factorial : ℝ)) / ((n + 1 : ℕ) : ℝ)) -
      sphericalPowerMomentMean n k * sphericalPowerMomentMean n l := by
  rw [covariance_eq_sub (memLp_sphericalPowerMoment_two n k) (memLp_sphericalPowerMoment_two n l)]
  change (∫ u, sphericalPowerMoment k u * sphericalPowerMoment l u ∂sphericalCoordinateShareLaw (n + 1)) -
    (∫ u, sphericalPowerMoment k u ∂sphericalCoordinateShareLaw (n + 1)) *
    (∫ u, sphericalPowerMoment l u ∂sphericalCoordinateShareLaw (n + 1)) = _
  rw [integral_sphericalPowerMoment_mul, integral_sphericalPowerMoment, integral_sphericalPowerMoment]

end NHBandPoisson
