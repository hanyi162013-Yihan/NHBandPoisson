module

public import NHBandPoisson.SelectedMultiRowEigenlineShareLimit
public import NHBandPoisson.ComplexGramLimitLaplace

/-! Distinct Gaussian rows multiply their complex Gram determinant
factors conditionally on the geometry and the common covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator NNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem squaredProjectionRows_complexValuesOfEuclidean
    (z : R → EuclideanSpace ℝ (I × Fin 2)) :
    squaredProjectionRows (fun r ↦ complexValuesOfEuclidean (z r)) =
      fun r ↦ squaredComplexEuclideanCoordinates (z r) := by
  ext r j
  change ‖complexValuesOfEuclidean (z r) j‖ ^ 2 = squaredComplexEuclideanCoordinates (z r) j
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [complexValuesOfEuclidean, squaredComplexEuclideanCoordinates, sq]

def geometrySquaredGaussianProjectionRowsLaplaceTest (G : X →ᵇ ℝ) (s : R → I → ℝ≥0) :
    (X × Matrix R I ℝ) →ᵇ ℝ :=
  G.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    ∏ r, (squaredComplexShareLaplaceTest (s r)).compContinuous
      ⟨fun p ↦ p.2 r, (continuous_apply r).comp continuous_snd⟩

theorem geometrySquaredGaussianProjectionRowsLaplaceTest_apply
    (G : X →ᵇ ℝ) (s : R → I → ℝ≥0) (p : X × Matrix R I ℝ) :
    geometrySquaredGaussianProjectionRowsLaplaceTest G s p =
      G p.1 * ∏ r, squaredComplexShareLaplaceTest (s r) (p.2 r) := by
  simp only [geometrySquaredGaussianProjectionRowsLaplaceTest, BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  rfl

set_option maxHeartbeats 4500000 in
theorem integral_geometrySquaredGaussianProjectionRowsLaplaceTest_eq_complexGram
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (G : X →ᵇ ℝ) (s : R → I → ℝ≥0) :
    (∫ p, geometrySquaredGaussianProjectionRowsLaplaceTest G s p ∂
      (squaredGaussianProjectionRowsWithGeometryLaw (R := R) Q : Measure (X × Matrix R I ℝ))) =
      ∫ q, G q.1 * ∏ r, complexGramLaplaceFactor q.2 (s r) ∂
        (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ : Measure (X × GaussianCovarianceCone (I × Fin 2)) := Q
  let κ := Measure.pi (fun _ : R ↦ stdGaussian V)
  let F := squaredGaussianProjectionRowsReadout (I := I) (X := X) (R := R)
  let L := geometrySquaredGaussianProjectionRowsLaplaceTest G s
  have hF : Measurable F := continuous_squaredGaussianProjectionRowsReadout.measurable
  have hI : Integrable (L ∘ F) (μ.prod κ) :=
    Integrable.of_bound (L.continuous.measurable.comp hF).aestronglyMeasurable ‖L‖
      (ae_of_all _ fun x ↦ L.norm_coe_le_norm (F x))
  change (∫ p, L p ∂(μ.prod κ).map F) = _
  rw [integral_map hF.aemeasurable L.continuous.aestronglyMeasurable]
  change (∫ p, (L ∘ F) p ∂μ.prod κ) = _
  rw [integral_prod (L ∘ F) hI]
  apply integral_congr_ae
  filter_upwards [hQ] with q hq
  let f (r : R) (z : V) := Real.exp (-(∑ j, (s r j : ℝ) *
    squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z)) j))
  have hRead (z : R → V) : L (F (q, z)) = G q.1 * ∏ r, f r (z r) := by
    change geometrySquaredGaussianProjectionRowsLaplaceTest G s (F (q, z)) = _
    rw [geometrySquaredGaussianProjectionRowsLaplaceTest_apply]
    change G q.1 * (∏ r, squaredComplexShareLaplaceTest (s r)
      (squaredProjectionRows (fun r ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (q.2, z r))) r)) = _
    simp only [squaredProjectionRows_complexValuesOfEuclidean, squaredComplexShareLaplaceTest_apply_squared, f]
  simp_rw [Function.comp_apply, hRead, integral_const_mul]
  change G q.1 * (∫ z, ∏ r, f r (z r) ∂κ) = _
  rw [integral_fintype_prod_eq_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  rw [show (∫ z, f r z ∂stdGaussian V) = _ from integral_stdGaussian_squaredComplexGaussian_exp q.2 (s r),
    complexGramLaplaceFactor, squaredComplexGaussianLaplaceFactor_eq_reconstructedGram_det _ _ hq]

theorem tendsto_geometrySquaredGaussianProjectionRowsLaplaceTest_of_weak
    (P : ℕ → ProbabilityMeasure (X × Matrix R I ℝ))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw (R := R) Q)))
    (G : X →ᵇ ℝ) (s : R → I → ℝ≥0) :
    Tendsto (fun n ↦ ∫ p, geometrySquaredGaussianProjectionRowsLaplaceTest G s p ∂
      (P n : Measure (X × Matrix R I ℝ))) atTop
      (𝓝 (∫ q, G q.1 * ∏ r, complexGramLaplaceFactor q.2 (s r) ∂
        (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak
    (geometrySquaredGaussianProjectionRowsLaplaceTest G s)
  rwa [integral_geometrySquaredGaussianProjectionRowsLaplaceTest_eq_complexGram Q hQ G s] at h

theorem tendsto_geometrySquaredGaussianProjectionRowsLaplaceTest_of_conditioned_weak
    (P : ℕ → ProbabilityMeasure (X × Matrix R I ℝ))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (D : Set (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (squaredGaussianProjectionRowsWithGeometryLaw (R := R)
      (conditionedObservationLaw (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) measurable_id D))))
    (G : X →ᵇ ℝ) (s : R → I → ℝ≥0) :
    Tendsto (fun n ↦ ∫ p, geometrySquaredGaussianProjectionRowsLaplaceTest G s p ∂
      (P n : Measure (X × Matrix R I ℝ))) atTop
      (𝓝 (∫ q, G q.1 * ∏ r, complexGramLaplaceFactor q.2 (s r) ∂
        (conditionedObservationLaw (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) measurable_id D :
          Measure (X × GaussianCovarianceCone (I × Fin 2))))) := by
  apply tendsto_geometrySquaredGaussianProjectionRowsLaplaceTest_of_weak P _ _ hWeak G s
  by_cases hD : (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) D = 0
  · simpa [conditionedObservationLaw, hD, observationLaw, Measure.map_id] using hQ
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD, Measure.map_id]
    exact cond_absolutelyContinuous.ae_le hQ

end NHBandPoisson
