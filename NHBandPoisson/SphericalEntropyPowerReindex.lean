module

public import NHBandPoisson.EuclideanGaussianReindex
public import NHBandPoisson.SphericalEntropyPowerMeanSquareCoupling
public import NHBandPoisson.EigenlineSiteEntropyPowerLimit

/-! Coordinates of the entropy–power vector can be repeated across
different sampling ranks before their block-mass weighting. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I J : Type*}

def reindexedSphericalEntropyPowerFluctuation (p : I → ℕ) (t : J → Option I) (n : ℕ)
    (u : Fin (n + 1) → ℝ) : EuclideanSpace ℝ J :=
  euclideanCoordinateReadout t (centeredSphericalEntropyPowerFluctuation p n u)

theorem reindexedSphericalEntropyPowerFluctuation_apply (p : I → ℕ) (t : J → Option I) (n : ℕ)
    (u : Fin (n + 1) → ℝ) (j : J) :
    reindexedSphericalEntropyPowerFluctuation p t n u j =
      centeredSphericalEntropyPowerCoordinate p n (t j) u := rfl

theorem continuous_reindexedSphericalEntropyPowerFluctuation (p : I → ℕ) (t : J → Option I) (n : ℕ) :
    Continuous (reindexedSphericalEntropyPowerFluctuation p t n) :=
  (euclideanCoordinateReadout t).continuous.comp (continuous_centeredSphericalEntropyPowerFluctuation p n)

variable [Fintype I] [Fintype J]

def reindexedSphericalEntropyPowerLaw (p : I → ℕ) (t : J → Option I) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ J) :=
  observationLaw (sphericalCoordinateShareLaw (n + 1))
    (continuous_reindexedSphericalEntropyPowerFluctuation p t n).measurable

theorem reindexedSphericalEntropyPowerLaw_eq_map (p : I → ℕ) (t : J → Option I) (n : ℕ) :
    reindexedSphericalEntropyPowerLaw p t n =
      (centeredSphericalEntropyPowerFluctuationLaw p n).map (euclideanCoordinateReadout t) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact (Measure.map_map (euclideanCoordinateReadout t).continuous.measurable
    (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable).symm

theorem memLp_reindexedSphericalEntropyPowerLaw_coordinate (p : I → ℕ) (t : J → Option I)
    (n : ℕ) (j : J) : MemLp (fun x : EuclideanSpace ℝ J ↦ x j) 2
      (reindexedSphericalEntropyPowerLaw p t n : Measure (EuclideanSpace ℝ J)) := by
  rw [reindexedSphericalEntropyPowerLaw_eq_map]
  let T := euclideanCoordinateReadout t
  have he := (PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).measurable
  exact (memLp_map_measure_iff he.aestronglyMeasurable T.continuous.measurable.aemeasurable).mpr
    (memLp_centeredSphericalEntropyPowerFluctuationLaw_coordinate p n (t j))

theorem integral_reindexedSphericalEntropyPowerLaw_coordinate (p : I → ℕ) (t : J → Option I)
    (n : ℕ) (j : J) :
    (∫ x : EuclideanSpace ℝ J, x j ∂(reindexedSphericalEntropyPowerLaw p t n : Measure (EuclideanSpace ℝ J))) =
      0 := by
  rw [reindexedSphericalEntropyPowerLaw_eq_map]
  let T := euclideanCoordinateReadout t
  have he := (PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).measurable
  change (∫ x : EuclideanSpace ℝ J, x j ∂
    (centeredSphericalEntropyPowerFluctuationLaw p n : Measure (EuclideanSpace ℝ (Option I))).map T) = 0
  rw [integral_map T.continuous.measurable.aemeasurable he.aestronglyMeasurable]
  exact integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate p n (t j)

def reindexedSphericalEntropyPowerCovariance (p : I → ℕ) (t : J → Option I) :
    GaussianCovarianceCone J :=
  ⟨(sphericalEntropyPowerCovariance p).submatrix t t, (posSemidef_sphericalEntropyPowerCovariance p).submatrix t⟩

variable [DecidableEq I] [DecidableEq J]

theorem tendsto_reindexedSphericalEntropyPowerLaw (p : I → ℕ) (t : J → Option I) :
    Tendsto (reindexedSphericalEntropyPowerLaw p t) atTop
      (𝓝 (zeroMeanMultivariateGaussianLaw (reindexedSphericalEntropyPowerCovariance p t).val)) := by
  let T := euclideanCoordinateReadout t
  have h := (ProbabilityMeasure.continuous_map T.continuous).continuousAt.tendsto.comp
    (tendsto_centeredSphericalEntropyPowerFluctuationLaw p)
  have hQ : (sphericalEntropyPowerGaussianLaw p).map T =
      zeroMeanMultivariateGaussianLaw (reindexedSphericalEntropyPowerCovariance p t).val := by
    apply ProbabilityMeasure.toMeasure_injective
    change (multivariateGaussian (0 : EuclideanSpace ℝ (Option I)) (sphericalEntropyPowerCovariance p)).map T =
      multivariateGaussian (0 : EuclideanSpace ℝ J) ((sphericalEntropyPowerCovariance p).submatrix t t)
    have hMP := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian t (0 : EuclideanSpace ℝ (Option I))
      (posSemidef_sphericalEntropyPowerCovariance p)).map_eq
    simpa only [T, map_zero] using hMP
  rw [hQ] at h
  exact h.congr fun n ↦ (reindexedSphericalEntropyPowerLaw_eq_map p t n).symm

theorem exists_reindexedSphericalEntropyPower_meanSquareCoupling (p : I → ℕ) (t : J → Option I) :
    ∃ C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ J × EuclideanSpace ℝ J),
      (∀ n, (C n).map Prod.fst = reindexedSphericalEntropyPowerLaw p t n) ∧
      (∀ n, (C n).map Prod.snd = zeroMeanMultivariateGaussianLaw (reindexedSphericalEntropyPowerCovariance p t).val) ∧
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ J × EuclideanSpace ℝ J,
        ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ J × EuclideanSpace ℝ J))) atTop (𝓝 0) := by
  let K := reindexedSphericalEntropyPowerCovariance p t
  refine exists_euclideanLaw_meanSquareCoupling_of_weak _ _ (tendsto_reindexedSphericalEntropyPowerLaw p t)
    (memLp_reindexedSphericalEntropyPowerLaw_coordinate p t) (memLp_multivariateGaussian_coordinate K.val) ?_
  intro j
  change Tendsto _ atTop (𝓝 (∫ x : EuclideanSpace ℝ J, (x j) ^ 2 ∂multivariateGaussian 0 K.val))
  rw [integral_multivariateGaussian_coordinate_sq K.property]
  change Tendsto _ atTop (𝓝 (sphericalEntropyPowerCovariance p (t j) (t j)))
  refine (tendsto_integral_centeredSphericalEntropyPowerFluctuationLaw_coordinate_sq p (t j)).congr fun n ↦ ?_
  rw [reindexedSphericalEntropyPowerLaw_eq_map]
  let T := euclideanCoordinateReadout t
  have he := ((PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).pow 2).measurable
  change _ = ∫ x : EuclideanSpace ℝ J, (x j) ^ 2 ∂
    (centeredSphericalEntropyPowerFluctuationLaw p n : Measure (EuclideanSpace ℝ (Option I))).map T
  exact (integral_map T.continuous.measurable.aemeasurable he.aestronglyMeasurable).symm

end NHBandPoisson
