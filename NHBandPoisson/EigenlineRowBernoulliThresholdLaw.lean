module

public import NHBandPoisson.OrderedEigenlineRowThresholds
public import NHBandPoisson.UnitExponentialThresholdBernoulli

/-! Thresholds at distinct rows of one selected eigenline are independent
Bernoulli variables, jointly independent of the limiting observed geometry. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 4300000 in
theorem map_eigenlineRowThresholdLabel_const_eq_product
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ a ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), a.2 ∈ unitGramCovariances I)
    {K : Type*} [MeasurableSpace K] {c : X → K} (hc : Measurable c)
    (j : I) {k : ℕ} (r : Fin k → ℕ) (hr : Injective r) (d : Fin k → ℝ) :
    (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))).map
        (eigenlineRowThresholdLabel c r (fun _ ↦ j) d) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map (c ∘ Prod.fst)).prod
        (Measure.pi (fun i ↦ bernoulliMeasure true false (unitExponentialThresholdParameter (d i)))) := by
  let S (p : X × (ℕ → I → ℝ)) := (p.1, fun r' ↦ p.2 r' j)
  let T (x : ℕ → ℝ) (i : Fin k) := decide (d i < x (r i))
  have hS : Measurable S := measurable_fst.prodMk (measurable_pi_iff.mpr fun r' ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply r').comp measurable_snd))
  have hT : Measurable T := measurable_pi_iff.mpr fun i ↦
    (measurable_unitExponentialThreshold (d i)).comp (measurable_pi_apply (r i))
  change (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))).map
    (Prod.map c T ∘ S) = _
  rw [← Measure.map_map (hc.prodMap hT) hS,
    map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_eigenline Q hQ j,
    ← Measure.map_prod_map _ _ hc hT, Measure.map_map hc measurable_fst]
  exact congrArg _ (map_orderedUnitExp_thresholds_eq_pi r hr d)

end NHBandPoisson
