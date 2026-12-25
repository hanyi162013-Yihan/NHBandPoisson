module

public import NHBandPoisson.SphericalParticipationExactVariance
public import NHBandPoisson.SphericalParticipationFluctuation
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The spherical participation fluctuation centered at its exact
finite-width expectation converges with its second moment. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def centeredSphericalParticipation (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) + 1) * (normalizedBlockShareIPR u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2))

theorem measurable_centeredSphericalParticipation (n : ℕ) : Measurable (centeredSphericalParticipation n) :=
  ((measurable_normalizedBlockShareIPR (n + 1)).sub_const _).const_mul _

def centeredSphericalParticipationLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (sphericalCoordinateShareLaw (n + 1)) (measurable_centeredSphericalParticipation n)

theorem memLp_centeredSphericalParticipation_two (n : ℕ) :
    MemLp (centeredSphericalParticipation n) 2 (sphericalCoordinateShareLaw (n + 1)) :=
  ((memLp_normalizedBlockShareIPR_two n).sub (memLp_const _)).const_mul _

theorem integral_centeredSphericalParticipation (n : ℕ) :
    (∫ u, centeredSphericalParticipation n u ∂sphericalCoordinateShareLaw (n + 1)) = 0 := by
  unfold centeredSphericalParticipation
  rw [integral_const_mul, integral_sub ((memLp_normalizedBlockShareIPR_two n).integrable (by norm_num))
    (integrable_const _), integral_normalizedBlockShareIPR, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem variance_centeredSphericalParticipation (n : ℕ) :
    variance (centeredSphericalParticipation n) (sphericalCoordinateShareLaw (n + 1)) =
      4 * ((n : ℝ) + 1) ^ 3 * (n : ℝ) /
        (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  unfold centeredSphericalParticipation
  rw [variance_const_mul, variance_sub_const (memLp_normalizedBlockShareIPR_two n).aestronglyMeasurable,
    variance_normalizedBlockShareIPR, Real.sq_sqrt (by positivity)]
  rw [← mul_div_assoc]
  ring

theorem tendsto_variance_centeredSphericalParticipation :
    Tendsto (fun n : ℕ ↦ variance (centeredSphericalParticipation n) (sphericalCoordinateShareLaw (n + 1)))
      atTop (𝓝 4) := by
  simp_rw [variance_centeredSphericalParticipation]
  let s (n : ℕ) := (n : ℝ) + 1
  let g n := (s n)⁻¹
  have hS : Tendsto s atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hG : Tendsto g atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hS
  have hNum : Tendsto (fun n ↦ 4 * (1 - g n)) atTop (𝓝 4) := by simpa using (hG.const_sub 1).const_mul 4
  have hA : Tendsto (fun n ↦ (1 + g n) ^ 2) atTop (𝓝 1) := by simpa using (hG.const_add 1).pow 2
  have hB : Tendsto (fun n ↦ 1 + 2 * g n) atTop (𝓝 1) := by simpa using (hG.const_mul 2).const_add 1
  have hC : Tendsto (fun n ↦ 1 + 3 * g n) atTop (𝓝 1) := by simpa using (hG.const_mul 3).const_add 1
  have hDen := (hA.mul hB).mul hC
  simp only [mul_one] at hDen
  have h := hNum.div hDen one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  change 4 * (1 - g n) / ((1 + g n) ^ 2 * (1 + 2 * g n) * (1 + 3 * g n)) = _
  unfold g s
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem dist_sphericalParticipationFluctuation_centered_le (n : ℕ) (u : Fin (n + 1) → ℝ) :
    dist (sphericalParticipationFluctuation (n + 1) u) (centeredSphericalParticipation n u) ≤
      2 / Real.sqrt ((n : ℝ) + 1) := by
  change |Real.sqrt ((n + 1 : ℕ) : ℝ) * (normalizedBlockShareIPR u - 2) -
      Real.sqrt ((n : ℝ) + 1) * (normalizedBlockShareIPR u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2))| ≤ _
  push_cast
  have hEq : Real.sqrt ((n : ℝ) + 1) * (normalizedBlockShareIPR u - 2) -
      Real.sqrt ((n : ℝ) + 1) * (normalizedBlockShareIPR u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      -(2 * Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    have hh : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  linarith

set_option maxHeartbeats 950000 in
theorem tendsto_centeredSphericalParticipationLaw :
    Tendsto centeredSphericalParticipationLaw atTop (𝓝 participationGaussianLaw) := by
  have hWidth : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_succ n) tendsto_id
  have hS : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hS)).const_mul 2
    simpa [div_eq_mul_inv] using h
  apply tendsto_observationLaw_of_dist_tendsto_zero (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    (fun n ↦ (continuous_sphericalParticipationFluctuation (n + 1)).measurable)
    measurable_centeredSphericalParticipation (tendsto_sphericalParticipationFluctuationLaw.comp hWidth)
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hD.eventually (gt_mem_nhds hε)] with n hn
  have hEq : {u : Fin (n + 1) → ℝ | ε < dist (sphericalParticipationFluctuation (n + 1) u)
      (centeredSphericalParticipation n u)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact (hu.trans_le (dist_sphericalParticipationFluctuation_centered_le n u)).not_gt hn
  rw [hEq, measureReal_empty]

theorem memLp_id_centeredSphericalParticipationLaw_two (n : ℕ) :
    MemLp (id : ℝ → ℝ) 2 (centeredSphericalParticipationLaw n : Measure ℝ) := by
  change MemLp (id : ℝ → ℝ) 2 ((sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalParticipation n))
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_centeredSphericalParticipation n).aemeasurable]
  exact memLp_centeredSphericalParticipation_two n

theorem integral_id_centeredSphericalParticipationLaw (n : ℕ) :
    (∫ x : ℝ, x ∂(centeredSphericalParticipationLaw n : Measure ℝ)) = 0 := by
  change (∫ x : ℝ, x ∂(sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalParticipation n)) = _
  exact (integral_map (measurable_centeredSphericalParticipation n).aemeasurable
    measurable_id.aestronglyMeasurable).trans (integral_centeredSphericalParticipation n)

theorem integral_sq_centeredSphericalParticipationLaw (n : ℕ) :
    (∫ x : ℝ, x ^ 2 ∂(centeredSphericalParticipationLaw n : Measure ℝ)) =
      variance (centeredSphericalParticipation n) (sphericalCoordinateShareLaw (n + 1)) := by
  change (∫ x : ℝ, x ^ 2 ∂(sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalParticipation n)) = _
  have hSq : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  rw [integral_map (measurable_centeredSphericalParticipation n).aemeasurable hSq.aestronglyMeasurable,
    variance_eq_sub (memLp_centeredSphericalParticipation_two n)]
  change _ = (∫ x, centeredSphericalParticipation n x ^ 2 ∂sphericalCoordinateShareLaw (n + 1)) -
    (∫ x, centeredSphericalParticipation n x ∂sphericalCoordinateShareLaw (n + 1)) ^ 2
  rw [integral_centeredSphericalParticipation, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]

theorem memLp_id_participationGaussianLaw_two :
    MemLp (id : ℝ → ℝ) 2 (participationGaussianLaw : Measure ℝ) :=
  memLp_id_gaussianReal 2

theorem integral_id_participationGaussianLaw :
    (∫ x : ℝ, x ∂(participationGaussianLaw : Measure ℝ)) = 0 :=
  integral_id_gaussianReal

theorem integral_sq_participationGaussianLaw :
    (∫ x : ℝ, x ^ 2 ∂(participationGaussianLaw : Measure ℝ)) = 4 := by
  have h := variance_eq_sub memLp_id_participationGaussianLaw_two
  change variance id (participationGaussianLaw : Measure ℝ) =
    (∫ x : ℝ, x ^ 2 ∂(participationGaussianLaw : Measure ℝ)) -
      (∫ x : ℝ, x ∂(participationGaussianLaw : Measure ℝ)) ^ 2 at h
  rw [integral_id_participationGaussianLaw, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  rw [← h]
  change variance id (gaussianReal 0 4) = _
  rw [variance_id_gaussianReal]
  norm_num

theorem tendsto_integral_sq_centeredSphericalParticipationLaw :
    Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂(centeredSphericalParticipationLaw n : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ, x ^ 2 ∂(participationGaussianLaw : Measure ℝ))) := by
  simp only [integral_sq_centeredSphericalParticipationLaw, integral_sq_participationGaussianLaw]
  exact tendsto_variance_centeredSphericalParticipation

end NHBandPoisson
