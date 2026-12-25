module

public import NHBandPoisson.PeriodicCountConditionedBlockCoincidenceMultiRowLimit
public import NHBandPoisson.ComplexGramProjectionRowsLaplace

/-! The conditional transform of all selected rows and blocks is a
product of positive reciprocal complex Gram determinants, one per row.
It holds jointly with the Poisson spectrum under any positive count event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator BoundedContinuousFunction NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedBlockCoincidenceMultiRowGramLaplaceSubsequenceLaw : Prop :=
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
        ∀ {r : ℕ}, ∀ e : ∀ n, Fin (L n) → Fin r ↪ Fin (W n + 2),
        ∀ {m : ℕ} {B : Fin m → Set ℂ}, ∀ hB : (∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
          let hG n := measurable_periodicOrderedSpectralCountGeometry (W := W n + 2) (L := L n) (σ n) (z n) hB
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (σ n) (z n) (rankIndexWithFallback _ (q j))
          let hM n := (hC n).prodMk (measurable_selectedScaledSharedBlockMultiRowShares left (hR n) (hb n) (e n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) ∧
            (∀ᵐ a ∂(Q : Measure (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2))),
              a.2 ∈ realifiedComplexCovariances (Fin k) ∧
                (a.1.2, a.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            (∀ (f : OrderedSpectralBlockGeometry m k →ᵇ ℝ) (v : Fin r → Fin k → ℝ≥0),
              Tendsto (fun n ↦ ∫ p, geometrySquaredGaussianProjectionRowsLaplaceTest f v p ∂
                (observationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n)) :
                  Measure (OrderedSpectralBlockGeometry m k × Matrix (Fin r) (Fin k) ℝ)))
                atTop (𝓝 (∫ x, f x.1 * ∏ j, complexGramLaplaceFactor x.2 (v j) ∂
                  (Q : Measure (OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2)))))) ∧
            ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
              let Y := OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2)
              let D : Set Y := (fun x ↦ x.1.1.2) ⁻¹' C
              ∀ (f : OrderedSpectralBlockGeometry m k →ᵇ ℝ) (v : Fin r → Fin k → ℝ≥0),
                Tendsto (fun n ↦ ∫ p, geometrySquaredGaussianProjectionRowsLaplaceTest f v p ∂
                  (conditionedObservationLaw (matrixLaw (W (t n) + 2) (L (t n))) (hM (t n))
                    (scaledSpectralCountVectorEvent (σ (t n)) (z (t n)) B C) :
                      Measure (OrderedSpectralBlockGeometry m k × Matrix (Fin r) (Fin k) ℝ)))
                  atTop (𝓝 (∫ x, f x.1 * ∏ j, complexGramLaplaceFactor x.2 (v j) ∂
                    (conditionedObservationLaw (Q : Measure Y) measurable_id D : Measure Y)))

set_option maxHeartbeats 4800000 in
theorem bulkPeriodicCountConditionedBlockCoincidenceMultiRowGramLaplaceSubsequenceLaw_of_shareLimit
    (hShare : BulkPeriodicCountConditionedBlockCoincidenceMultiRowSubsequenceLaw) :
    BulkPeriodicCountConditionedBlockCoincidenceMultiRowGramLaplaceSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ σ k left q b hb hbInv r e m B hB hBb hG hC hR hM
  obtain ⟨t, Q, ht, hQ, hSupp, hCov, hWeak, hCond⟩ :=
    hShare δ hδ hδ' W L hL hW hN hScale z hz left q hb hbInv e (B := B) hB hBb
  let Y := OrderedSpectralBlockGeometry m k × GaussianCovarianceCone (Fin k × Fin 2)
  have hReal : ∀ᵐ x ∂(Q : Measure Y), x.2 ∈ realifiedComplexCovariances (Fin k) :=
    ae_realifiedComplexCovariance_of_projection_weak_limit
      (fun n ↦ matrixLaw (W (t n) + 2) (L (t n))) (fun n ↦ hC (t n))
      (fun n ↦ measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb (t n)))
        (measurable_conjSelectedNormalizedSharedBlockDirections left (hR (t n)) (hb (t n)))) hCov
  refine ⟨t, Q, ht, hQ, hReal.and (hSupp.mono fun _ h ↦ h.2), ?_, ?_⟩
  · intro f v
    exact tendsto_geometrySquaredGaussianProjectionRowsLaplaceTest_of_weak _ Q hReal hWeak f v
  · intro C hPos Y D f v
    exact tendsto_geometrySquaredGaussianProjectionRowsLaplaceTest_of_conditioned_weak _ Q D hReal (hCond C hPos) f v

end NHBandPoisson
