module

public import NHBandPoisson.OrderedComplexGaussianProjectionRowsLaw
public import NHBandPoisson.UnitComplexGramCoordinateLaw

/-! Given a unit-diagonal Gram law, the full Gaussian row sequence of
each fixed line is iid circular Gaussian and independent of the geometry. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 5000000 in
theorem map_orderedComplexGaussianProjectionRowsWithGeometryLaw_eigenline
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (j : I) :
    (orderedComplexGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℂ))).map
      (fun p ↦ (p.1, fun r ↦ p.2 r j)) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).prod
        (Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))) := by
  let A := X × GaussianCovarianceCone (I × Fin 2)
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ : Measure A := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let κ := Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))
  let F := orderedComplexGaussianProjectionRowsReadout (X := X) (I := I)
  let S (p : X × (ℕ → I → ℂ)) := (p.1, fun r ↦ p.2 r j)
  let R (p : A × (ℕ → V)) (r : ℕ) := (F p).2 r j
  have hF : Measurable F := continuous_orderedComplexGaussianProjectionRowsReadout.measurable
  have hR : Measurable R := measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply r).comp (measurable_snd.comp hF))
  have hS : Measurable S := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply j).comp ((measurable_pi_apply r).comp measurable_snd))
  have hFibre : ∀ᵐ q ∂μ, ν.map (fun z ↦ R (q, z)) = κ.map (fun x : ℕ → ℂ ↦ x) := by
    filter_upwards [hQ] with q hq
    let T (z : V) := complexValuesOfEuclidean (sampleGaussianAtCovariance (q.2, z)) j
    have hT : Measurable T := ((continuous_apply j).comp (continuous_complexValuesOfEuclidean.comp
      (continuous_sampleGaussianAtCovariance.comp (continuous_const.prodMk continuous_id)))).measurable
    change (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)).map (fun z : ℕ → V ↦ fun r ↦ T (z r)) =
      (Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))).map id
    rw [Measure.map_id, Measure.infinitePi_map_pi _ (fun _ ↦ hT)]
    exact congrArg Measure.infinitePi
      (funext fun _ ↦ map_stdGaussian_complexCoordinate_eq_circularGaussian q.2 hq j)
  change ((μ.prod ν).map F).map S = (μ.map Prod.fst).prod κ
  rw [Measure.map_map hS hF]
  have hProd : (μ.prod κ).map (Prod.map Prod.fst id) = (μ.map Prod.fst).prod κ := by
    rw [← Measure.map_prod_map μ κ measurable_fst measurable_id, Measure.map_id]
  rw [← hProd]
  exact map_prod_of_matching_fibre_laws μ ν κ measurable_fst hR measurable_snd hFibre

end NHBandPoisson
