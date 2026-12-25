module

public import NHBandPoisson.SphericalPowerMomentMeanSquareCoupling
public import NHBandPoisson.CenteredVectorLawCoupling
public import NHBandPoisson.CoordinateWeightedProductSums

/-! Uniform replacement by Gaussian block fluctuations for different
unit-length weights at each of finitely many power orders. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_sphericalPowerGaussian_coordinate (p : I → ℕ) (i : I) :
    (∫ x : EuclideanSpace ℝ I, x i ∂(sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I))) = 0 :=
  integral_multivariateGaussian_coordinate (sphericalPowerMomentCovariance p) i

omit [DecidableEq I] in
theorem integral_centeredSphericalPowerMomentFluctuationLaw_coordinate (p : I → ℕ) (n : ℕ) (i : I) :
    (∫ x : EuclideanSpace ℝ I, x i ∂(centeredSphericalPowerMomentFluctuationLaw p n :
      Measure (EuclideanSpace ℝ I))) = 0 := by
  let e (x : EuclideanSpace ℝ I) := x i
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
  change (∫ x, e x ∂(sphericalCoordinateShareLaw (n + 1)).map
      (centeredSphericalPowerMomentFluctuation p n)) = 0
  rw [integral_map (continuous_centeredSphericalPowerMomentFluctuation p n).measurable.aemeasurable
    he.aestronglyMeasurable]
  exact integral_centeredSphericalPowerCoordinate n (p i)

omit [DecidableEq I] in
theorem memLp_centeredSphericalPowerMomentFluctuationLaw_coordinate (p : I → ℕ) (n : ℕ) (i : I) :
    MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (centeredSphericalPowerMomentFluctuationLaw p n :
      Measure (EuclideanSpace ℝ I)) := by
  let e (x : EuclideanSpace ℝ I) := x i
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
  change MemLp e 2 ((sphericalCoordinateShareLaw (n + 1)).map (centeredSphericalPowerMomentFluctuation p n))
  exact (memLp_map_measure_iff he.aestronglyMeasurable
    (continuous_centeredSphericalPowerMomentFluctuation p n).measurable.aemeasurable).mpr
      (memLp_centeredSphericalPowerCoordinate_two n (p i))

theorem centeredSphericalPowerMoment_coupling_difference (p : I → ℕ) (n : ℕ)
    {ν : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I)}
    (h₁ : MeasurePreserving Prod.fst ν (centeredSphericalPowerMomentFluctuationLaw p n : Measure (EuclideanSpace ℝ I)))
    (h₂ : MeasurePreserving Prod.snd ν (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I))) :
    (∀ i : I, MemLp (fun x : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ x.2 i - x.1 i) 2 ν) ∧
    (∀ i : I, (∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I, x.2 i - x.1 i ∂ν) = 0) :=
  centeredEuclideanLawCoupling_difference h₁ h₂
    (memLp_centeredSphericalPowerMomentFluctuationLaw_coordinate p n)
    (memLp_sphericalPowerGaussian_coordinate p)
    (integral_centeredSphericalPowerMomentFluctuationLaw_coordinate p n)
    (integral_sphericalPowerGaussian_coordinate p)

set_option maxHeartbeats 2000000 in
theorem tendsto_weightedSphericalPowerMomentLaw_of_gaussianLaw (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (w : ∀ n, I → Fin (L n) → ℝ) (hw : ∀ n i, (∑ j, (w n i j) ^ 2) = 1)
    (Q : ProbabilityMeasure (EuclideanSpace ℝ I))
    (hQ : Tendsto (fun n ↦ coordinateWeightedProductSumLaw
      (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)) (w n) measurable_id) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ coordinateWeightedProductSumLaw (sphericalCoordinateShareLaw (N n + 1)) (w n)
      (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable) atTop (𝓝 Q) := by
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalPowerMoment_meanSquareCoupling p
  let V := EuclideanSpace ℝ I
  let ν n := (C (N n) : Measure (V × V))
  let μ n := Measure.pi (fun _ : Fin (L n) ↦ ν n)
  let F n := coordinateWeightedProductSum (w n) (Prod.fst : V × V → V)
  let G n := coordinateWeightedProductSum (w n) (Prod.snd : V × V → V)
  have h₁ n : MeasurePreserving (Prod.fst : V × V → V) (ν n)
      (centeredSphericalPowerMomentFluctuationLaw p (N n) : Measure V) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hC₁ (N n))⟩
  have h₂ n : MeasurePreserving (Prod.snd : V × V → V) (ν n) (sphericalPowerGaussianLaw p : Measure V) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure (hC₂ (N n))⟩
  have hF n : Measurable (F n) := measurable_coordinateWeightedProductSum _ measurable_fst
  have hG n : Measurable (G n) := measurable_coordinateWeightedProductSum _ measurable_snd
  have hGLaw n : observationLaw (μ n) (hG n) =
      coordinateWeightedProductSumLaw (sphericalPowerGaussianLaw p : Measure V) (w n) measurable_id :=
    coordinateWeightedProductSumLaw_of_measurePreserving (h₂ n) (w n) measurable_id
  have hFLaw n : observationLaw (μ n) (hF n) =
      coordinateWeightedProductSumLaw (sphericalCoordinateShareLaw (N n + 1)) (w n)
        (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable := by
    have hMP : MeasurePreserving (centeredSphericalPowerMomentFluctuation p (N n))
        (sphericalCoordinateShareLaw (N n + 1)) (centeredSphericalPowerMomentFluctuationLaw p (N n) : Measure V) :=
      ⟨(continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable, rfl⟩
    exact (coordinateWeightedProductSumLaw_of_measurePreserving (h₁ n) (w n) measurable_id).trans
      (coordinateWeightedProductSumLaw_of_measurePreserving hMP (w n) measurable_id).symm
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (G n x) (F n x)}) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n ↦ (∫ x : V × V, ‖x.1 - x.2‖ ^ 2 ∂ν n) / ε ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ν, zero_div] using (hMoment.comp hN).div_const (ε ^ 2)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hScale
    obtain ⟨hD, hMean⟩ := centeredSphericalPowerMoment_coupling_difference p (N n) (h₁ n) (h₂ n)
    have h := measureReal_coordinateWeightedProductSum_far_le (ν n) (w n) (hw n)
      (F := Prod.snd) (G := Prod.fst) hD hMean hε
    simpa only [G, F, μ, norm_sub_rev] using h
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hG hF (by simpa only [hGLaw] using hQ) hClose
  simpa only [hFLaw] using h

end NHBandPoisson
