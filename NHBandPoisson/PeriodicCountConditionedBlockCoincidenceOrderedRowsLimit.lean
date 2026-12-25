module

public import NHBandPoisson.PeriodicCountConditionedBlockCoincidenceMultiRowLimit
public import NHBandPoisson.OrderedSharedBlockEigenlineRowsLimit

/-! A single covariance subsequence gives every coordinate of a growing
block jointly with the Poisson geometry. Every finite prefix uses the
same Gram law, including after positive window-count conditioning. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedBlockCoincidenceOrderedRowsSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
      let σ n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
      ∀ {k : ℕ} (left : Fin k → Bool) (q : Fin k → ℕ)
        {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
        (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
        ∀ {m : ℕ} {B : Fin m → Set ℂ}, ∀ hB : (∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
          let hG n := measurable_periodicOrderedSpectralCountGeometry (W := W n + 2) (L := L n) (σ n) (z n) hB
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (σ n) (z n) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
              (measurable_conjSelectedNormalizedSharedBlockDirections left (hR n) (hb n)))
          let hM n := (hC n).prodMk (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hR n) (hb n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) ∧
            (∀ᵐ a ∂(Q : Measure (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2))),
              a.2 ∈ unitComplexProjectionCovarianceBox (Fin k) ∧
                (a.1.2, a.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) ((hC (t n)).prodMk (hK (t n))))
              atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n)))
              atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
              let D : Set (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2)) :=
                (fun p ↦ p.1.1.2) ⁻¹' C
              Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
                (scaledSpectralCountVectorEvent (σ (t n)) (z (t n)) B C))
                atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw
                  (conditionedObservationLaw (Q : Measure (OrderedSpectralBlockGeometry m k ×
                    GaussianCovarianceCone (Fin k × Fin 2))) measurable_id D)))

set_option maxHeartbeats 6900000 in
theorem bulkPeriodicCountConditionedBlockCoincidenceOrderedRowsSubsequenceLaw_of_finiteRows
    (hFinite : BulkPeriodicCountConditionedBlockCoincidenceMultiRowSubsequenceLaw) :
    BulkPeriodicCountConditionedBlockCoincidenceOrderedRowsSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ k left q b hb hbInv m B hB hBb hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (OrderedSpectralCountGeometry m)
  let μ n := matrixLaw (W n + 2) (L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (unitaryBlockConjugation U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hSupport n : ∀ᵐ A ∂μ n, HasPositiveOrientedBlockRepresentatives A :=
    ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives false (by omega : 0 < W n + 2) (hL n)
  have hGInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicOrderedSpectralCountGeometry_unitary (σ n) (z n) B U A
  have hRInv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (σ n) (z n)
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) U A
  let e₀ (n : ℕ) (_ : Fin (L n)) : Fin 0 ↪ Fin (W n + 2) :=
    finiteRowPrefixEmbedding (Nat.zero_le _)
  obtain ⟨t, Q, ht, hQ, hQS, hCov, _, _⟩ :=
    hFinite δ hδ hδ' W L hL hW hN hScale z hz left q hb hbInv e₀ (B := B) hB hBb
  let μ' n : Measure (BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) := μ (t n)
  let : ∀ n, NeZero ((L ∘ t) n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (t n)))
  have hCInv n (U : BlockUnitaryFamily ((W ∘ t) n + 2) ((L ∘ t) n))
      (A : BandMatrix ((W ∘ t) n + 2) ((L ∘ t) n)) :
      (periodicOrderedSpectralCountGeometry (σ (t n)) (z (t n)) B (unitaryBlockConjugation U A),
        blockCoincidence (fun j ↦ b (t n) j (unitaryBlockConjugation U A))) =
      (periodicOrderedSpectralCountGeometry (σ (t n)) (z (t n)) B A,
        blockCoincidence (fun j ↦ b (t n) j A)) :=
    Prod.ext (hGInv (t n) U A) (congrArg blockCoincidence (funext fun j ↦ hbInv (t n) j U A))
  have hWeak := tendsto_orderedSelectedScaledSharedBlockEigenlineRows_with_geometry
    (W ∘ t) (L ∘ t) (hW.comp ht.tendsto_atTop) μ' (fun n ↦ hInv (t n)) (fun n ↦ hSupport (t n))
    left (fun n ↦ hR (t n)) (fun n ↦ hRInv (t n)) (fun n ↦ hC (t n)) hCInv
    (fun n ↦ hb (t n)) (fun n ↦ hbInv (t n)) hCov
  refine ⟨t, Q, ht, hQ, hQS, hCov, hWeak, ?_⟩
  intro C hPos D
  let Y := OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2)
  let E₀ : Set (OrderedSpectralCountGeometry m) := Prod.snd ⁻¹' C
  let E : Set (OrderedSpectralBlockGeometry m k) := Prod.fst ⁻¹' E₀
  have hE₀ : IsClopen E₀ := (isClopen_discrete C).preimage continuous_snd
  have hE : IsClopen E := hE₀.preimage continuous_fst
  have hP : 0 < (Q : Measure Y).real (Prod.fst ⁻¹' E) := by
    change 0 < (Q : Measure Y).real ((fun p : Y ↦ p.1.1) ⁻¹' E₀)
    have hRead : Measurable (fun p : Y ↦ p.1.1) := measurable_fst.comp measurable_fst
    rw [← map_measureReal_apply (μ := (Q : Measure Y)) hRead hE₀.1.measurableSet]
    change 0 < ((Q.map (fun p ↦ p.1.1) : ProbabilityMeasure (OrderedSpectralCountGeometry m)) :
      Measure (OrderedSpectralCountGeometry m)).real E₀
    rw [hQ]
    change 0 < (MarkedPoissonSample.law.map (poissonOrderedSpectralCountGeometry B)).real E₀
    rwa [map_measureReal_apply (measurable_poissonOrderedSpectralCountGeometry hB) hE₀.1.measurableSet]
  let κ := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin k × Fin 2)))
  let F := orderedSquaredGaussianProjectionRowsReadout (I := Fin k) (X := OrderedSpectralBlockGeometry m k)
  have hF : Measurable F := continuous_orderedSquaredGaussianProjectionRowsReadout.measurable
  exact tendsto_conditionedObservationLaw_of_geometry κ hF rfl μ' (fun n ↦ hC (t n))
    (fun n ↦ measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hR (t n)) (hb (t n))) hWeak hE hP

end NHBandPoisson
