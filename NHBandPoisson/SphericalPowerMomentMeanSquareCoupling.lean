module

public import NHBandPoisson.CenteredSphericalPowerMoments
public import NHBandPoisson.EuclideanWeakSecondMomentCoupling
public import NHBandPoisson.MultivariateGaussianCoordinateMoments

/-! The Gaussian approximation of a whole vector of exact-centered
power sums holds under a mean-square coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

instance isGaussian_sphericalPowerGaussianLaw (p : I → ℕ) :
    IsGaussian (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)) := by
  change IsGaussian (multivariateGaussian (0 : EuclideanSpace ℝ I) (sphericalPowerMomentCovariance p))
  infer_instance

theorem memLp_sphericalPowerGaussian_coordinate (p : I → ℕ) (i : I) :
    MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)) :=
  memLp_multivariateGaussian_coordinate (sphericalPowerMomentCovariance p) i

theorem integral_sphericalPowerGaussian_coordinate_sq (p : I → ℕ) (i : I) :
    (∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂(sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I))) =
      sphericalPowerMomentCovariance p i i :=
  integral_multivariateGaussian_coordinate_sq (posSemidef_sphericalPowerMomentCovariance p) i

theorem exists_centeredSphericalPowerMoment_meanSquareCoupling (p : I → ℕ) :
    ∃ C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I),
      (∀ n, (C n).map Prod.fst = centeredSphericalPowerMomentFluctuationLaw p n) ∧
      (∀ n, (C n).map Prod.snd = sphericalPowerGaussianLaw p) ∧
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
        ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0) := by
  refine exists_euclideanLaw_meanSquareCoupling_of_weak _ _ (tendsto_centeredSphericalPowerMomentFluctuationLaw p)
    ?_ (memLp_sphericalPowerGaussian_coordinate p) ?_
  · intro n i
    let F := centeredSphericalPowerMomentFluctuation p n
    let e (x : EuclideanSpace ℝ I) := x i
    have hF := (continuous_centeredSphericalPowerMomentFluctuation p n).measurable
    have hE : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
    change MemLp e 2 ((sphericalCoordinateShareLaw (n + 1)).map F)
    exact (memLp_map_measure_iff hE.aestronglyMeasurable hF.aemeasurable).mpr
      (memLp_centeredSphericalPowerCoordinate_two n (p i))
  · intro i
    rw [integral_sphericalPowerGaussian_coordinate_sq p i]
    refine (tendsto_width_mul_covariance_sphericalPowerMoment (p i) (p i)).congr fun n ↦ ?_
    let F := centeredSphericalPowerMomentFluctuation p n
    let e (x : EuclideanSpace ℝ I) := x i
    have hF := (continuous_centeredSphericalPowerMomentFluctuation p n).measurable
    have hE : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
    change _ = ∫ x : EuclideanSpace ℝ I, (e x) ^ 2 ∂(sphericalCoordinateShareLaw (n + 1)).map F
    rw [integral_map hF.aemeasurable (hE.pow_const 2).aestronglyMeasurable]
    change _ = ∫ u, (centeredSphericalPowerCoordinate n (p i) u) ^ 2 ∂sphericalCoordinateShareLaw (n + 1)
    simpa only [pow_two] using (integral_centeredSphericalPowerCoordinate_mul n (p i) (p i)).symm

end NHBandPoisson
