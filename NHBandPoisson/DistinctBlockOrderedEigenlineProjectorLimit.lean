module

public import NHBandPoisson.IndependentEigenlineProjectorLaw
public import NHBandPoisson.OrderedEigenlineProjectorComponentLimit

/-! Asymptotically distinct selected blocks give the independent full
projector limit along the whole sequence, with the retained geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

set_option maxHeartbeats 9900000 in
theorem tendsto_orderedRingOpenSelectedEigenlineProjectorRows_of_distinctBlocks
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hL : ∀ n, 4 ≤ L n)
    (ordinaryOpen left : I → Bool)
    {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (hDistinct : Tendsto (fun n ↦ (matrixLaw (W n + 2) (L n)).real
      {x | ¬ Injective (fun j ↦ b n j x)}) atTop (𝓝 0))
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {Q : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) (hg n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n + 2) (L n)) ((hg n).prodMk
      (measurable_orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left (hs n) (hb n))))
      atTop (𝓝 (independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q)) := by
  let a n := ringOpenSelectedNormalizedDirections ordinaryOpen left (s n) (b n)
  have ha n : Measurable (a n) :=
    measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hs n) (hb n)
  have hNorm n : ∀ᵐ x ∂matrixLaw (W n + 2) (L n), ∀ j, directionLengthSq (a n x j) = 1 :=
    (ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView
      (by omega : 0 < W n + 2) (hL n)).mono fun _ h j ↦
        directionLengthSq_ringOpenSelectedNormalizedDirections_eq_one ordinaryOpen left (s n) (b n) h j
  have hCov := tendsto_selectedBlockCovariance_with_geometry_of_distinctBlocks W L
    (fun n ↦ matrixLaw (W n + 2) (L n)) hg (fun n ↦ measurable_pi_iff.mpr (hb n))
    hDistinct ha hNorm hGeom
  have hWeak := tendsto_orderedRingOpenSelectedEigenlineProjectorRows_with_geometry
    W L hW hL ordinaryOpen left hs hsInv hb hbInv hg hgInv hCov
  rwa [orderedGaussianProjectionProjectorGeometryLaw_map_independentComplexCovariance Q] at hWeak

set_option maxHeartbeats 8600000 in
theorem tendsto_eigenlineProjectorThresholdLabel_of_independentWeak
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ))) (Q : ProbabilityMeasure X)
    (hWeak : Tendsto P atTop (𝓝 (independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q)))
    {c : X → K} (hc : Continuous c) {k : ℕ} (rs : Fin k → ℕ × ℕ) (i : Fin k → I) (imag : Fin k → Bool)
    (hPart : ∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) (b : Fin k → ℝ) :
    let Y := X × (ℕ × ℕ → I → ℂ)
    let U := eigenlineProjectorThresholdLabel c rs i imag b
    let hU := measurable_eigenlineProjectorThresholdLabel hc.measurable rs i imag b
    let ν : Measure Y := independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin k → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
        (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  let Q' := Q.map (fun x ↦ (x, independentComplexCovariance I))
  have hQ' : ∀ᵐ p ∂(Q' : Measure (X × GaussianCovarianceCone (I × Fin 2))), p.2 ∈ unitGramCovariances I :=
    (ae_map_independentComplexCovariance (I := I) Q).mono fun _ h ↦
      h ▸ independentComplexCovariance_mem_unitGramCovariances
  have hId : orderedGaussianProjectionProjectorGeometryLaw Q' = independentEigenlineProjectorRowsWithGeometryLaw Q :=
    orderedGaussianProjectionProjectorGeometryLaw_map_independentComplexCovariance Q
  have h := tendsto_eigenlineProjectorThresholdLabel_of_weak P Q' hQ' (hId.symm ▸ hWeak) hc rs i imag hPart b
  simpa only [hId] using h

end NHBandPoisson
