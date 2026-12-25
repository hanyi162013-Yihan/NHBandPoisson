module

public import NHBandPoisson.PeriodicEntropyPowerPointProcess
public import NHBandPoisson.OrderedGaussianMarkLaplace

/-! The mixed Poisson marking limit gives an explicit Laplace
formula in terms of the random array of covariance matrices. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {I : Type*} [Fintype I] [DecidableEq I]

def orderedProfileGaussianMarkLaplaceExpectation
    (Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone I))) (left : Bool)
    (f : CompactLaplaceTest (AnchorDirectionPoint (EuclideanSpace ℝ I))) : ℝ :=
  ∫ a, (∏' q : ℕ, ∫ u, Real.exp (-f.val (a.1 q left, u))
    ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (a.2 q).val)
    ∂(Q : Measure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone I)))

def BulkPeriodicEntropyPowerLaplaceSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ {J : Type*} [Fintype J] [DecidableEq J], ∀ p : J → ℕ, (∀ i, p i ≠ 0) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone (Option J)))),
        StrictMono t ∧
        Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles ∧
        ∀ f : CompactLaplaceTest (AnchorDirectionPoint (EuclideanSpace ℝ (Option J))),
          Tendsto (fun n ↦ ∫ x, (laplace (periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)) x) f : ℝ)
            ∂fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
            atTop (𝓝 (orderedProfileGaussianMarkLaplaceExpectation Q left f))

universe u

set_option maxHeartbeats 2100000 in
theorem bulkPeriodicEntropyPowerLaplaceSubsequenceLaw_of_pointProcess
    (hWeak : BulkPeriodicEntropyPowerPointProcessSubsequenceLaw.{u}) : BulkPeriodicEntropyPowerLaplaceSubsequenceLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left J _ _ p hp _ _ s
  obtain ⟨t, Q, ht, hQ, _, _, hPoint⟩ := hWeak δ hδ hδ' W L hL hW hN hScale z hz left (I := J) p hp
  refine ⟨t, Q, ht, hQ, ?_⟩
  intro f
  let V := EuclideanSpace ℝ (Option J)
  let X := AnchorDirectionPointProcess V
  let F (x : X) := (laplace x f : ℝ)
  have hF : Continuous F := continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hF 1 (fun x ↦ by
    have hx := (laplace x f).property
    exact (Real.norm_of_nonneg hx.1).symm ▸ hx.2)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPoint) G
  have hRead n : (∫ x, G x ∂observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
      (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)))) =
      ∫ x, F (periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)) x)
        ∂fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)) :=
    integral_map (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n))).aemeasurable
      G.continuous.measurable.aestronglyMeasurable
  have hTarget : (∫ x, G x ∂(orderedRankGaussianMarkedLaw Q).map (orderedProfileMarkPointProcess left)) =
      orderedProfileGaussianMarkLaplaceExpectation Q left f := by
    change (∫ x, F x ∂(orderedRankGaussianMarkedLaw Q : Measure _).map (orderedProfileMarkPointProcess left)) = _
    rw [integral_map (measurable_orderedProfileMarkPointProcess left).aemeasurable hF.measurable.aestronglyMeasurable]
    exact integral_orderedProfileGaussianMarkLaplace_eq_rank_product Q left hQ f
  change Tendsto (fun n ↦ ∫ x, G x ∂observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
    (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)))) atTop
    (𝓝 (∫ x, G x ∂(orderedRankGaussianMarkedLaw Q).map (orderedProfileMarkPointProcess left))) at h
  rw [hTarget] at h
  exact h.congr hRead

end NHBandPoisson
