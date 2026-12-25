module

public import NHBandPoisson.HaarSameRowProjectionFamily
public import NHBandPoisson.MatchingFibreObservationLaw

/-! Conditional on the complex Gram data, the numerator vector is
the vector of squared moduli of a centered realified complex Gaussian. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def squaredComplexEuclideanCoordinates (x : EuclideanSpace ℝ (I × Fin 2)) : I → ℝ :=
  fun j ↦ x (j, 0) ^ 2 + x (j, 1) ^ 2

theorem continuous_squaredComplexEuclideanCoordinates :
    Continuous (squaredComplexEuclideanCoordinates (I := I)) :=
  continuous_pi fun j ↦ ((PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (j, 0)).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) (j, 1)).pow 2)

theorem projectionFamilySquaredShares_eq_euclidean {J : Type*} [Fintype J] (a : I → J → ℂ) :
    projectionFamilySquaredShares a =
      squaredComplexEuclideanCoordinates ∘ complexProjectionFamilyEuclidean a := by
  funext z j
  unfold projectionFamilySquaredShares squaredComplexEuclideanCoordinates
  change ‖complexProjectionFamily a z j‖ ^ 2 =
    (if (0 : Fin 2) = 0 then (complexProjectionFamily a z j).re else (complexProjectionFamily a z j).im) ^ 2 +
      (if (1 : Fin 2) = 0 then (complexProjectionFamily a z j).re else (complexProjectionFamily a z j).im) ^ 2
  rw [if_pos rfl, if_neg (by decide), Complex.sq_norm, Complex.normSq_apply]
  ring

theorem map_circularGaussian_pi_projectionFamilySquaredShares {J : Type*} [Fintype J] [DecidableEq J]
    (σ : ℝ≥0) (a : I → J → ℂ) :
    (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (projectionFamilySquaredShares a) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (I × Fin 2)) (complexProjectionRealCovariance σ a)).map
        (squaredComplexEuclideanCoordinates (I := I)) := by
  rw [projectionFamilySquaredShares_eq_euclidean, ← Measure.map_map continuous_squaredComplexEuclideanCoordinates.measurable
    (continuous_complexProjectionFamilyEuclidean a).measurable, map_circularGaussian_pi_complexProjectionFamilyEuclidean]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def squaredComplexGaussianReadout
    (p : (X × GaussianCovarianceCone (I × Fin 2)) × EuclideanSpace ℝ (I × Fin 2)) : X × (I → ℝ) :=
  (p.1.1, squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (p.1.2, p.2)))

theorem continuous_squaredComplexGaussianReadout :
    Continuous (squaredComplexGaussianReadout (X := X) (I := I)) :=
  (continuous_id.prodMap continuous_squaredComplexEuclideanCoordinates).comp continuous_gaussianCovarianceReadout

def squaredComplexGaussianMarkedLaw (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    ProbabilityMeasure (X × (I → ℝ)) :=
  observationLaw ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).prod
    (stdGaussian (EuclideanSpace ℝ (I × Fin 2)))) continuous_squaredComplexGaussianReadout.measurable

theorem continuous_squaredComplexGaussianMarkedLaw [PseudoMetrizableSpace X] :
    Continuous (squaredComplexGaussianMarkedLaw (X := X) (I := I)) := by
  let T := Prod.map (id : X → X) (squaredComplexEuclideanCoordinates (I := I))
  have hT : Continuous T := continuous_id.prodMap continuous_squaredComplexEuclideanCoordinates
  have hEq : squaredComplexGaussianMarkedLaw (X := X) (I := I) =
      fun Q ↦ (gaussianCovarianceMarkedLaw Q).map T := by
    funext Q
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map hT.measurable continuous_gaussianCovarianceReadout.measurable).symm
  rw [hEq]
  exact (ProbabilityMeasure.continuous_map hT).comp continuous_gaussianCovarianceMarkedLaw


set_option maxHeartbeats 3500000 in
theorem observationLaw_projectionFamilySquaredShares_eq_squaredComplexGaussianMarkedLaw
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℝ≥0)
    {g : Ω → X} (hg : Measurable g) {a : Ω → I → J → ℂ} (ha : Measurable a) :
    observationLaw (μ.prod (Measure.pi (fun _ : J ↦ circularGaussian σ)))
        ((hg.comp measurable_fst).prodMk (continuous_projectionFamilySquaredShares_joint.measurable.comp
          ((ha.comp measurable_fst).prodMk measurable_snd))) =
      squaredComplexGaussianMarkedLaw (observationLaw μ
        (hg.prodMk ((continuous_complexProjectionCovarianceCone σ).measurable.comp ha))) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let κ := stdGaussian V
  let ν := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let K (x : Ω) := complexProjectionCovarianceCone σ (a x)
  let R (x : Ω) := (g x, K x)
  let F (p : Ω × (J → ℂ)) := projectionFamilySquaredShares (a p.1) p.2
  let G (p : Ω × V) := squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K p.1, p.2))
  let T := squaredComplexGaussianReadout (I := I) (X := X)
  have hK : Measurable K := (continuous_complexProjectionCovarianceCone σ).measurable.comp ha
  have hR : Measurable R := hg.prodMk hK
  have hF : Measurable F := continuous_projectionFamilySquaredShares_joint.measurable.comp
    ((ha.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := continuous_squaredComplexEuclideanCoordinates.measurable.comp
    (continuous_sampleGaussianAtCovariance.measurable.comp ((hK.comp measurable_fst).prodMk measurable_snd))
  have hT : Measurable T := continuous_squaredComplexGaussianReadout.measurable
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun z ↦ F (x, z)) = κ.map (fun z ↦ G (x, z)) := by
    apply ae_of_all
    intro x
    let S (z : V) := sampleGaussianAtCovariance (K x, z)
    have hS : Measurable S :=
      continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
    change ν.map (projectionFamilySquaredShares (a x)) = κ.map (squaredComplexEuclideanCoordinates ∘ S)
    rw [← Measure.map_map continuous_squaredComplexEuclideanCoordinates.measurable hS,
      show κ.map S = _ from map_stdGaussian_sampleGaussianAtCovariance (K x)]
    exact map_circularGaussian_pi_projectionFamilySquaredShares σ (a x)
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.prod ν).map (fun p ↦ (g p.1, F p)) = ((μ.map R).prod κ).map T
  have hProd : (μ.map R).prod κ = (μ.prod κ).map (Prod.map R id) := by
    rw [← Measure.map_prod_map μ κ hR measurable_id, Measure.map_id]
  rw [hProd, Measure.map_map hT (hR.prodMap measurable_id)]
  exact map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre

end NHBandPoisson
