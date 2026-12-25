module

public import NHBandPoisson.OpenCountConditionedBlockCoincidenceOrderedRowsLimit
public import NHBandPoisson.OrderedEigenlineRowThresholds

/-! Open-chain spectral window counts and finite families of ordered
coordinate-share thresholds have a joint total variation limit. All
positive label events admit a conditional weak limit on the same subsequence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkOpenThresholdConditionedEigenlineRowsSubsequenceLaw : Prop :=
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
              a.2 ∈ unitGramCovariances (Fin k) ∧
                (a.1.2, a.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (openMatrixLaw (W (t n) + 2) (L (t n))) ((hC (t n)).prodMk (hK (t n))))
              atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (openMatrixLaw (W (t n) + 2) (L (t n))) (hM (t n)))
              atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            let Y := OrderedSpectralBlockGeometry m k × (ℕ → Fin k → ℝ)
            let P n := observationLaw (openMatrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
            let ν : Measure Y := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
            ∀ {u : ℕ} (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
              let c (x : OrderedSpectralBlockGeometry m k) := x.1.2
              let U := eigenlineRowThresholdLabel c r i d
              let hU := measurable_eigenlineRowThresholdLabel (measurable_snd.comp measurable_fst) r i d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
                (fun E ↦ (ν.map U).real E) atTop ∧
              ∀ E : Set ((Fin m → ℕ) × (Fin u → Bool)), 0 < ν.real (U ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hU) (U ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E)))

set_option maxHeartbeats 6900000 in
theorem bulkOpenThresholdConditionedEigenlineRowsSubsequenceLaw_of_orderedRows
    (hRows : BulkOpenCountConditionedBlockCoincidenceOrderedRowsSubsequenceLaw) :
    BulkOpenThresholdConditionedEigenlineRowsSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ k left q b hb hbInv m B hB hBb hG hC hR hK hM
  obtain ⟨t, Q, ht, hQ, hQS, hCov, hWeak, _⟩ :=
    hRows δ hδ hδ' W L hL hW hN hScale z hz left q hb hbInv (B := B) hB hBb
  have hUnitLim := hQS.mono fun _ h ↦ h.1
  refine ⟨t, Q, ht, hQ, hQS, hCov, hWeak, ?_⟩
  intro Y P ν u r i d c U hU
  exact tendsto_eigenlineRowThresholdLabel_of_weak P Q hUnitLim hWeak
    (continuous_snd.comp continuous_fst : Continuous c) r i d

end NHBandPoisson
