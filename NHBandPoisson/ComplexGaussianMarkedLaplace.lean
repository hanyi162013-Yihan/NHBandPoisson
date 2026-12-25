module

public import NHBandPoisson.SquaredComplexGaussianCovarianceLaplace
public import NHBandPoisson.PairedGaussianSquareLaplace
public import NHBandPoisson.GeometryPreservingObservationConditioning

/-! The determinant factor integrates against the full limiting geometry
and covariance law, with the same formula after count conditioning. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator NNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def squaredComplexShareLaplaceTest (s : I → ℝ≥0) : (I → ℝ) →ᵇ ℝ :=
  ∏ j, (pairedShareLaplaceTest (s j).coe_nonneg (le_refl (0 : ℝ))).compContinuous
    ⟨fun x ↦ (x j, (0 : ℝ)), (continuous_apply j).prodMk continuous_const⟩

theorem squaredComplexShareLaplaceTest_apply (s : I → ℝ≥0) (x : I → ℝ) :
    squaredComplexShareLaplaceTest s x = Real.exp (-(∑ j, (s j : ℝ) * max (x j) 0)) := by
  have hF (j : I) :
      pairedShareLaplaceTest (s j).coe_nonneg (le_refl (0 : ℝ)) (x j, 0) =
        Real.exp (-((s j : ℝ) * max (x j) 0)) := by
    change Real.exp (-((s j : ℝ) * max (x j) 0 + 0 * max 0 0)) = _
    simp
  simp only [squaredComplexShareLaplaceTest, BoundedContinuousFunction.prod_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hF]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem squaredComplexShareLaplaceTest_apply_squared (s : I → ℝ≥0) (x : EuclideanSpace ℝ (I × Fin 2)) :
    squaredComplexShareLaplaceTest s (squaredComplexEuclideanCoordinates x) =
      Real.exp (-(∑ j, (s j : ℝ) * squaredComplexEuclideanCoordinates x j)) := by
  rw [squaredComplexShareLaplaceTest_apply]
  have hNonneg j : 0 ≤ squaredComplexEuclideanCoordinates x j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  simp only [max_eq_left (hNonneg _)]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def geometrySquaredComplexGaussianLaplaceTest (G : X →ᵇ ℝ) (s : I → ℝ≥0) : (X × (I → ℝ)) →ᵇ ℝ :=
  G.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    (squaredComplexShareLaplaceTest s).compContinuous ⟨Prod.snd, continuous_snd⟩

set_option maxHeartbeats 2600000 in
theorem integral_geometrySquaredComplexGaussianLaplaceTest
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) (G : X →ᵇ ℝ) (s : I → ℝ≥0) :
    (∫ p, geometrySquaredComplexGaussianLaplaceTest G s p ∂
      (squaredComplexGaussianMarkedLaw Q : Measure (X × (I → ℝ)))) =
      ∫ q, G q.1 * squaredComplexGaussianLaplaceFactor q.2 s ∂
        (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))) := by
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ : Measure (X × GaussianCovarianceCone (I × Fin 2)) := Q
  let κ := stdGaussian V
  let F := squaredComplexGaussianReadout (I := I) (X := X)
  let L := geometrySquaredComplexGaussianLaplaceTest G s
  have hF : Measurable F := continuous_squaredComplexGaussianReadout.measurable
  have hI : Integrable (L ∘ F) (μ.prod κ) :=
    Integrable.of_bound (L.continuous.measurable.comp hF).aestronglyMeasurable ‖L‖
      (ae_of_all _ fun x ↦ L.norm_coe_le_norm (F x))
  change (∫ p, L p ∂(μ.prod κ).map F) = _
  rw [integral_map hF.aemeasurable L.continuous.aestronglyMeasurable]
  change (∫ p, (L ∘ F) p ∂μ.prod κ) = _
  rw [integral_prod (L ∘ F) hI]
  apply integral_congr_ae
  filter_upwards with q
  have hRead (z : V) : L (F (q, z)) =
      G q.1 * Real.exp (-(∑ j, (s j : ℝ) * squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z)) j)) := by
    change G q.1 * squaredComplexShareLaplaceTest s (squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z))) = _
    rw [squaredComplexShareLaplaceTest_apply_squared]
  simp_rw [Function.comp_apply, hRead, integral_const_mul]
  rw [show (∫ z : V, Real.exp (-(∑ j, (s j : ℝ) *
      squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (q.2, z)) j)) ∂κ) = _ from
    integral_stdGaussian_squaredComplexGaussian_exp q.2 s]

theorem tendsto_geometrySquaredComplexGaussianLaplaceTest_of_weak
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hWeak : Tendsto P atTop (𝓝 (squaredComplexGaussianMarkedLaw Q)))
    (G : X →ᵇ ℝ) (s : I → ℝ≥0) :
    Tendsto (fun n ↦ ∫ p, geometrySquaredComplexGaussianLaplaceTest G s p ∂(P n : Measure (X × (I → ℝ))))
      atTop (𝓝 (∫ q, G q.1 * squaredComplexGaussianLaplaceFactor q.2 s ∂
        (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (geometrySquaredComplexGaussianLaplaceTest G s)
  rwa [integral_geometrySquaredComplexGaussianLaplaceTest Q G s] at h

end NHBandPoisson
