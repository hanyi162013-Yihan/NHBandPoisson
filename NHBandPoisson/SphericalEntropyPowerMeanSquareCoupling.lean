module

public import NHBandPoisson.CenteredSphericalEntropyPowerFluctuations
public import NHBandPoisson.EuclideanWeakSecondMomentCoupling
public import NHBandPoisson.MultivariateGaussianCoordinateMoments

/-! Joint exact-centered entropy and power fluctuations admit one
mean-square coupling to their joint Gaussian limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate
    (p : I → ℕ) (n : ℕ) (i : Option I) :
    MemLp (fun x : EuclideanSpace ℝ (Option I) ↦ x i) 2
      (centeredSphericalEntropyPowerFluctuationLaw p n : Measure (EuclideanSpace ℝ (Option I))) := by
  let e (x : EuclideanSpace ℝ (Option I)) := x i
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : Option I ↦ ℝ) i).measurable
  change MemLp e 2 ((sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalEntropyPowerFluctuation p n))
  exact (memLp_map_measure_iff he.aestronglyMeasurable
    (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable.aemeasurable).mpr
    (memLp_centeredSphericalEntropyPowerCoordinate_two p n i)

theorem integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate
    (p : I → ℕ) (n : ℕ) (i : Option I) :
    (∫ x : EuclideanSpace ℝ (Option I), x i ∂(centeredSphericalEntropyPowerFluctuationLaw p n :
      Measure (EuclideanSpace ℝ (Option I)))) = 0 := by
  let e (x : EuclideanSpace ℝ (Option I)) := x i
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : Option I ↦ ℝ) i).measurable
  change (∫ x, e x ∂(sphericalCoordinateShareLaw (n + 1)).map
    (centeredSphericalEntropyPowerFluctuation p n)) = 0
  rw [integral_map (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable.aemeasurable
    he.aestronglyMeasurable]
  exact integral_centeredSphericalEntropyPowerCoordinate p n i

theorem integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate_sq
    (p : I → ℕ) (n : ℕ) (i : Option I) :
    (∫ x : EuclideanSpace ℝ (Option I), (x i) ^ 2 ∂(centeredSphericalEntropyPowerFluctuationLaw p n :
      Measure (EuclideanSpace ℝ (Option I)))) =
      ∫ u, centeredSphericalEntropyPowerCoordinate p n i u ^ 2 ∂sphericalCoordinateShareLaw (n + 1) := by
  let e (x : EuclideanSpace ℝ (Option I)) := (x i) ^ 2
  have he : Measurable e := ((PiLp.continuous_apply 2 (fun _ : Option I ↦ ℝ) i).pow 2).measurable
  exact integral_map (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable.aemeasurable
    he.aestronglyMeasurable

theorem tendsto_integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate_sq
    (p : I → ℕ) (i : Option I) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Option I), (x i) ^ 2 ∂
      (centeredSphericalEntropyPowerFluctuationLaw p n : Measure (EuclideanSpace ℝ (Option I))))
      atTop (𝓝 (sphericalEntropyPowerCovariance p i i)) := by
  simp_rw [integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate_sq]
  cases i with
  | none =>
    change Tendsto (fun n ↦ ∫ u, centeredSphericalEntropyFluctuation n u ^ 2 ∂sphericalCoordinateShareLaw (n + 1))
      atTop (𝓝 (Real.pi ^ 2 / 3 - 3))
    have h := tendsto_integral_sq_centeredSphericalEntropyFluctuationLaw
    rw [integral_sq_sphericalEntropyGaussianLaw, exponentialEntropyScoreVariance_eq] at h
    refine h.congr fun n ↦ ?_
    change (∫ x : ℝ, x ^ 2 ∂(sphericalCoordinateShareLaw (n + 1)).map
      (centeredSphericalEntropyFluctuation n)) = _
    exact integral_map (continuous_centeredSphericalEntropyFluctuation n).measurable.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable
  | some i =>
    refine (tendsto_width_mul_covariance_sphericalPowerMoment (p i) (p i)).congr fun n ↦ ?_
    simpa only [centeredSphericalEntropyPowerCoordinate, pow_two] using
      (integral_centeredSphericalPowerCoordinate_mul n (p i) (p i)).symm

set_option maxHeartbeats 1000000 in
theorem exists_centeredSphericalEntropyPower_meanSquareCoupling [DecidableEq I] (p : I → ℕ) :
    ∃ C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Option I) × EuclideanSpace ℝ (Option I)),
      (∀ n, (C n).map Prod.fst = centeredSphericalEntropyPowerFluctuationLaw p n) ∧
      (∀ n, (C n).map Prod.snd = sphericalEntropyPowerGaussianLaw p) ∧
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Option I) × EuclideanSpace ℝ (Option I),
        ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ (Option I) × EuclideanSpace ℝ (Option I))))
        atTop (𝓝 0) := by
  refine exists_euclideanLaw_meanSquareCoupling_of_weak _ _ (tendsto_centeredSphericalEntropyPowerFluctuationLaw p)
    (memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate p)
    (memLp_multivariateGaussian_coordinate _) ?_
  intro i
  change Tendsto _ atTop (𝓝 (∫ x : EuclideanSpace ℝ (Option I), (x i) ^ 2 ∂
    multivariateGaussian 0 (sphericalEntropyPowerCovariance p)))
  rw [integral_multivariateGaussian_coordinate_sq (posSemidef_sphericalEntropyPowerCovariance p)]
  exact tendsto_integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate_sq p i

end NHBandPoisson
