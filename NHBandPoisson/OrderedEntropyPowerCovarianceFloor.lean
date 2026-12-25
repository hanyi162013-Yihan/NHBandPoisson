module

public import NHBandPoisson.WeightedGaussianCovarianceFloor
public import NHBandPoisson.EntropyPowerCovarianceNondegenerate
public import NHBandPoisson.PeriodicOrderedEntropyPowerSubsequence

/-! Every covariance in the full ordered limit stays uniformly
nondegenerate when the chosen power orders are distinct and at least two. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem siteEntropyPowerProjectorCovariance_mem_floor {L : ℕ} (p : I → ℕ) {c : ℝ}
    (hc : (sphericalEntropyPowerCovariance p - c • 1).PosSemidef)
    (m : Fin L → ℝ) (hm : ∃ b, m b ≠ 0) :
    siteEntropyPowerProjectorCovariance p m ∈ covarianceWithFloor c := by
  obtain ⟨b, hb⟩ := hm
  exact posSemidef_profileGaussianCovariance_sub_smul_one (posSemidef_sphericalEntropyPowerCovariance p) hc
    (fun i ↦ unitBlockPowerWeights (entropyPowerWeightOrder p i) m)
    (fun i ↦ sum_unitBlockPowerWeights_sq (entropyPowerWeightOrder p i) m hb)

theorem ae_periodicOrderedEntropyPowerCovariances_mem_floor
    {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))] (hL : 4 ≤ L)
    (p : I → ℕ) {c : ℝ} (hc : (sphericalEntropyPowerCovariance p - c • 1).PosSemidef)
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    ∀ᵐ x ∂fullOrientedLineAnchorLaw (W + 1) L, ∀ q,
      periodicOrderedEntropyPowerCovariances p left s z x q ∈ covarianceWithFloor c := by
  filter_upwards [ae_periodicOrderedEigenpair_has_nonzero_blockMass hL left s z] with x hx
  exact fun q ↦ siteEntropyPowerProjectorCovariance_mem_floor p hc _ (hx q)

set_option maxHeartbeats 1900000 in
theorem exists_ae_uniformFloor_of_periodicOrderedEntropyPowerCovarianceLimit
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (hp : Injective p) (hOrder : ∀ i, 2 ≤ p i) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (left : ℕ → Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    {Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone (Option I)))}
    (hQ : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n)))) atTop (𝓝 Q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone (Option I)))), ∀ q,
      x.2 q ∈ covarianceWithFloor c := by
  obtain ⟨c, hc, hFloor⟩ := exists_posSemidef_sub_smul_one_of_posDef
    (posDef_sphericalEntropyPowerCovariance p hp hOrder)
  let Z := X × (ℕ → GaussianCovarianceCone (Option I))
  let S : Set Z := ⋂ q : ℕ, (fun a : Z ↦ a.2 q) ⁻¹' covarianceWithFloor c
  have hS : IsClosed S := isClosed_iInter fun q ↦
    (isClosed_covarianceWithFloor c).preimage ((continuous_apply q).comp continuous_snd)
  refine ⟨c, hc, ?_⟩
  let : PseudoMetricSpace Z := pseudoMetrizableSpacePseudoMetric _
  have h : ∀ᵐ a ∂(Q : Measure Z), a ∈ S := by
    apply ae_mem_closed_of_tendsto_probabilityMeasure hS hQ
    intro n
    have hm := (hH n).prodMk (measurable_periodicOrderedEntropyPowerCovariances p left (s n) (z n))
    apply (ae_map_iff hm.aemeasurable hS.measurableSet).mpr
    filter_upwards [ae_periodicOrderedEntropyPowerCovariances_mem_floor (hL n) p hFloor left (s n) (z n)] with x hx
    exact mem_iInter.mpr hx
  exact h.mono fun a ha q ↦ mem_iInter.mp ha q

end NHBandPoisson
