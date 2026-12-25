module

public import NHBandPoisson.ComplexGaussianMarkedLaplace
public import NHBandPoisson.PositiveComplexGramDeterminant

/-! The limiting joint transform can be written directly using the
positive complex Gram determinant, including after geometry conditioning. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator NNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def complexGramLaplaceFactor (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) : ℝ :=
  ((1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * complexGramFromRealCovariance K).det.re)⁻¹

theorem integral_geometrySquaredComplexGaussianLaplaceTest_eq_complexGram
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (G : X →ᵇ ℝ) (s : I → ℝ≥0) :
    (∫ p, geometrySquaredComplexGaussianLaplaceTest G s p ∂
      (squaredComplexGaussianMarkedLaw Q : Measure (X × (I → ℝ)))) =
      ∫ q, G q.1 * complexGramLaplaceFactor q.2 s ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) := by
  rw [integral_geometrySquaredComplexGaussianLaplaceTest]
  apply integral_congr_ae
  filter_upwards [hQ] with q hq
  rw [complexGramLaplaceFactor, squaredComplexGaussianLaplaceFactor_eq_reconstructedGram_det _ _ hq]

theorem tendsto_geometrySquaredComplexGaussianLaplaceTest_of_realified_weak
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)))
    (G : X →ᵇ ℝ) (s : I → ℝ≥0) :
    Tendsto (fun n ↦ ∫ p, geometrySquaredComplexGaussianLaplaceTest G s p ∂(P n : Measure (X × (I → ℝ))))
      atTop (𝓝 (∫ q, G q.1 * complexGramLaplaceFactor q.2 s ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (geometrySquaredComplexGaussianLaplaceTest G s)
  rwa [integral_geometrySquaredComplexGaussianLaplaceTest_eq_complexGram Q hQ G s] at h

theorem tendsto_geometrySquaredComplexGaussianLaplaceTest_of_conditioned_realified_weak
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ))) (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (D : Set (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ realifiedComplexCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (squaredComplexGaussianMarkedLaw
      (conditionedObservationLaw (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) measurable_id D))))
    (G : X →ᵇ ℝ) (s : I → ℝ≥0) :
    Tendsto (fun n ↦ ∫ p, geometrySquaredComplexGaussianLaplaceTest G s p ∂(P n : Measure (X × (I → ℝ))))
      atTop (𝓝 (∫ q, G q.1 * complexGramLaplaceFactor q.2 s ∂
        (conditionedObservationLaw (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) measurable_id D :
          Measure (X × GaussianCovarianceCone (I × Fin 2))))) := by
  apply tendsto_geometrySquaredComplexGaussianLaplaceTest_of_realified_weak P _ _ hWeak G s
  by_cases hD : (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) D = 0
  · simpa [conditionedObservationLaw, hD, observationLaw, Measure.map_id] using hQ
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD, Measure.map_id]
    exact cond_absolutelyContinuous.ae_le hQ

end NHBandPoisson
