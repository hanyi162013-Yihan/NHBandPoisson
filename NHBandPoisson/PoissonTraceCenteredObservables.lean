module

public import NHBandPoisson.PoissonTraceCenteredLimit
public import NHBandPoisson.PoissonBorelWindowCountLimit
public import NHBandPoisson.PoissonFullSequenceVagueLimit
public import NHBandPoisson.WeakObservationAlmostSureCoupling

/-! The trace-centered Poisson limit gives an actual full matrix
coupling and uniform joint count laws for compact continuity windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformly_compactPoissonWindowCountVectorLaw
    {W L : ℕ → ℕ} (μ : ∀ n, Measure (BandMatrix (W n) (L n)))
    [∀ n, IsProbabilityMeasure (μ n)] (s : ℕ → ℝ) (z : ℕ → ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw))
    {I : Type*} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hNull : ∀ i, volume (frontier (B i)) = 0) :
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B).real S)
      (fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) atTop := by
  let P (n : ℕ) := scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw B
  have hMeas (i : I) : MeasurableSet (B i) := (hB i).measurableSet
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw (μ n) (s n) (z n) hMeas
  let _ : IsProbabilityMeasure Q := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hMeas
  apply tendstoUniformly_discreteProbability_of_singletons P Q
  intro k
  apply (ENNReal.tendsto_toReal (measure_ne_top Q {k})).comp
  simpa only [P,Q,scaledBandWindowCountVectorLaw_singleton _ _ _ hMeas,
    PlanarPoissonSample.borelWindowCountVectorLaw_singleton_of_isCompact hB] using
    tendsto_scaledBandWindowCountProbabilities μ s z h hB hNull k

def BulkPoissonCompactWindowCountVariationLimit
    (M : ∀ W L : ℕ, Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (r : ℕ) (B : Fin r → Set ℂ), (∀ i, IsCompact (B i)) → (∀ i, volume (frontier (B i)) = 0) →
      TendstoUniformlyOn (fun n (p : ℂ × Set (Fin r → ℕ)) ↦
        (scaledBandWindowCountVectorLaw (M (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B).real p.2)
        (fun p ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real p.2) atTop (bulk δ ×ˢ univ)

theorem bulkPoissonCompactWindowCountVariation_of_pointProcess
    (M : ∀ W L : ℕ, Measure (BandMatrix W L)) [∀ W L, IsProbabilityMeasure (M W L)]
    {ν : ℕ → ℂ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
      (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    BulkPoissonCompactWindowCountVariationLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale r B hB hNull
  have hK : (bulk δ).Nonempty := ⟨0, by
    change ‖(0:ℂ)‖^2 ≤ 1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_events_of_all_centers
    (A := fun n w (S : Set (Fin r → ℕ)) ↦
      (scaledBandWindowCountVectorLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) w)) w B).real S)
    (u := fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) hK ?_
  intro z hz
  exact tendstoUniformly_compactPoissonWindowCountVectorLaw (fun n ↦ M (W n) (L n)) _ z
    (h δ hδ hδ' W L z hW hL hz hN hScale) hB hNull

theorem traceCenteredBulkPoissonWindowCountVariation_of_pointProcess {ν : ℕ → ℂ → ℝ}
    (h : TraceCenteredBulkPoissonPointProcessLimit ν) :
    BulkPoissonCompactWindowCountVariationLimit centeredRingLaw ν ∧
      BulkPoissonCompactWindowCountVariationLimit centeredOpenLaw ν :=
  ⟨bulkPoissonCompactWindowCountVariation_of_pointProcess centeredRingLaw
      (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L z hW hL hz hN hScale).1),
    bulkPoissonCompactWindowCountVariation_of_pointProcess centeredOpenLaw
      (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L z hW hL hz hN hScale).2)⟩

set_option maxHeartbeats 4000000 in
theorem bulkPoissonFullSequenceVagueLimit_of_pointProcess
    (M : ∀ W L : ℕ, Measure (BandMatrix W L)) [∀ W L, IsProbabilityMeasure (M W L)]
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
      (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    BulkPoissonFullSequenceVagueLimit M := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let A (n : ℕ) (B : BandMatrix (W n) (L n)) := PlanarVagueMeasure.ofFinite
    (fun i ↦ (s n:ℂ)*(orderedEigenvalues B i-z n))
  have hA (n : ℕ) : Measurable (A n) := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_orderedEigenvalues.eval (a := i)).sub_const (z n)).const_mul (s n:ℂ))
  have hDen (n : ℕ) : ν (W n) (z n) = bulkMeanDensityLimit (W n) (z n) :=
    tendsto_nhds_unique ((hν _ (hW n) _ hδ hδ').tendsto_at (hz n))
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) _ hδ hδ').tendsto_at (hz n))
  have hWk : Tendsto (fun n ↦ observationLaw (M (W n) (L n)) (hA n)) atTop (𝓝 unitPlanarPoissonLaw) := by
    refine (h δ hδ hδ' W L z hW hL hz hN hScale).congr fun n ↦ ?_
    rw [hDen n]
    rfl
  exact exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ M (W n) (L n)) PlanarPoissonSample.law A hA
    PlanarPoissonSample.configuration PlanarPoissonSample.continuous_configuration.measurable hWk

theorem traceCenteredBulkPoissonFullSequenceVagueLimit_of_pointProcess {ν : ℕ → ℂ → ℝ}
    (hν : IsBulkMeanDensity ν) (h : TraceCenteredBulkPoissonPointProcessLimit ν) :
    BulkPoissonFullSequenceVagueLimit centeredRingLaw ∧ BulkPoissonFullSequenceVagueLimit centeredOpenLaw :=
  ⟨bulkPoissonFullSequenceVagueLimit_of_pointProcess centeredRingLaw hν
      (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L z hW hL hz hN hScale).1),
    bulkPoissonFullSequenceVagueLimit_of_pointProcess centeredOpenLaw hν
      (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L z hW hL hz hN hScale).2)⟩

end NHBandPoisson

