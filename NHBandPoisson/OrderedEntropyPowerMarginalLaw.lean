module

public import NHBandPoisson.OrderedEntropyPowerCovarianceFloor
public import NHBandPoisson.OrderedGaussianMarkMarginals

/-! Each scalar marginal is an iid marking independent of geometry,
even when the mixed covariance within a rank depends on its profile. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem siteEntropyPowerProjectorCovariance_diag {L : ℕ} (p : I → ℕ) (m : Fin L → ℝ)
    (hm : ∃ b, m b ≠ 0) (i : Option I) :
    (siteEntropyPowerProjectorCovariance p m).val i i = sphericalEntropyPowerCovariance p i i := by
  obtain ⟨b, hb⟩ := hm
  change sphericalEntropyPowerCovariance p i i * ∑ b,
    unitBlockPowerWeights (entropyPowerWeightOrder p i) m b *
      unitBlockPowerWeights (entropyPowerWeightOrder p i) m b = _
  simp_rw [← pow_two]
  rw [sum_unitBlockPowerWeights_sq _ _ hb, mul_one]

set_option maxHeartbeats 1600000 in
theorem ae_diag_of_periodicOrderedEntropyPowerCovarianceLimit
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (left : ℕ → Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    {Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone (Option I)))}
    (hQ : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n)))) atTop (𝓝 Q))
    (i : Option I) :
    ∀ᵐ x ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone (Option I)))), ∀ q,
      (x.2 q).val i i = sphericalEntropyPowerCovariance p i i := by
  let Z := X × (ℕ → GaussianCovarianceCone (Option I))
  let S : Set Z := ⋂ q : ℕ, {x | (x.2 q).val i i = sphericalEntropyPowerCovariance p i i}
  have hS : IsClosed S := by
    refine isClosed_iInter fun q ↦ isClosed_eq ?_ continuous_const
    have he : Continuous (fun K : GaussianCovarianceCone (Option I) ↦ K.val i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (fun K : GaussianCovarianceCone (Option I) ↦ K.val)))
    exact he.comp ((continuous_apply q).comp continuous_snd)
  let : PseudoMetricSpace Z := pseudoMetrizableSpacePseudoMetric _
  have h : ∀ᵐ x ∂(Q : Measure Z), x ∈ S := by
    apply ae_mem_closed_of_tendsto_probabilityMeasure hS hQ
    intro n
    have hm := (hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n))
    apply (ae_map_iff hm.aemeasurable hS.measurableSet).mpr
    filter_upwards [ae_periodicOrderedEigenpair_has_nonzero_blockMass (W := W n) (L := L n) (hL n) left (s n) (z n)]
      with x hx
    exact mem_iInter.mpr fun q ↦ siteEntropyPowerProjectorCovariance_diag p _ (hx q) i
  exact h.mono fun x hx q ↦ mem_iInter.mp hx q

theorem map_orderedRankGaussianMarkedLaw_entropyPower_coordinate
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (left : ℕ → Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    {Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone (Option I)))}
    (hQ : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n)))) atTop (𝓝 Q))
    (i : Option I) :
    (orderedRankGaussianMarkedLaw Q).map (fun x ↦ (x.1, fun q ↦ x.2 q i)) =
      (Q.map Prod.fst).prod (iidOrderedAnchorDirectionLaw
        (zeroMeanGaussianLaw (sphericalEntropyPowerCovariance p i i).toNNReal)) :=
  map_orderedRankGaussianMarkedLaw_coordinate Q i _
    ((ae_diag_of_periodicOrderedEntropyPowerCovarianceLimit p W L hL left s z hH hQ i).mono fun _ h q ↦
      congrArg Real.toNNReal (h q))

end NHBandPoisson
