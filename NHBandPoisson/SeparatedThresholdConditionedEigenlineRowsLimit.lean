module

public import NHBandPoisson.SeparatedOrderedBorelCountGeometryLaw
public import NHBandPoisson.SelectedBlockCoincidenceOrderedRowsLimit
public import NHBandPoisson.OrderedEigenlineRowThresholds
public import NHBandPoisson.ConditionedPairedEigenlineCoordinateCovariance

/-! Selected radial eigenlines may come from different separating centers.
The ordered spectra and Borel counts at those centers retain their independent
Poisson laws jointly with the shared-block Gaussian row marks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev SeparatedOrderedBlockGeometry (C : Type*) (k : ℕ) :=
  SeparatedOrderedCountGeometry C × BlockCoincidenceMatrix (Fin k)

def separatedWindowCountReadout {C : Type*} {k m : ℕ} (c : Fin m → C) (w : Fin m → ℕ)
    (g : SeparatedOrderedBlockGeometry C k) : Fin m → ℕ :=
  fun j ↦ g.1.2 (c j) (w j)

theorem continuous_separatedWindowCountReadout {C : Type*} {k m : ℕ} (c : Fin m → C) (w : Fin m → ℕ) :
    Continuous (separatedWindowCountReadout (k := k) c w) :=
  continuous_pi fun j ↦ (continuous_apply (w j)).comp
    ((continuous_apply (c j)).comp (continuous_snd.comp continuous_fst))

def BulkSeparatedThresholdConditionedEigenlineRowsSubsequenceLaw (ordinaryOpen : Bool) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
      Tendsto (fun n ↦ poissonObservationErrorScale (W n + 2) ((W n + 2) * L n) (2 * R n + 1)) atTop (𝓝 0) →
      (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ (B : C → ℕ → Set ℂ) (hB : ∀ c j, MeasurableSet (B c j)), (∀ c j, Bornology.IsBounded (B c j)) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
        let v n c := z n + a n c / (s n : ℂ)
        let μ n := gaussianBlockBandLaw ordinaryOpen (W n + 2) (L n)
        ∀ {k : ℕ} (left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := measurable_separatedOrderedCountGeometry (W := W n + 2) (L := L n) (s n) (v n) hB
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (s n) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
              (measurable_conjSelectedNormalizedSharedBlockDirections left (hR n) (hb n)))
          let hM n := (hC n).prodMk (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hR n) (hb n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (SeparatedOrderedBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw (independentPlanarPoissonSampleLaw C)
              (measurable_separatedPoissonOrderedCountGeometry hB) ∧
            (∀ᵐ x ∂(Q : Measure (SeparatedOrderedBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
              x.2 ∈ unitGramCovariances (Fin k) ∧
                (x.1.2, x.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) (hM (t n))) atTop
              (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            let Y := SeparatedOrderedBlockGeometry C k × (ℕ → Fin k → ℝ)
            let P n := observationLaw (μ (t n)) (hM (t n))
            let ν : Measure Y := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
            ∀ {m u : ℕ} (countCenter : Fin m → C) (countWindow : Fin m → ℕ)
              (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
              let c := separatedWindowCountReadout (k := k) countCenter countWindow
              let U := eigenlineRowThresholdLabel c r i d
              let hU := measurable_eigenlineRowThresholdLabel
                (continuous_separatedWindowCountReadout countCenter countWindow).measurable r i d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
                (fun E ↦ (ν.map U).real E) atTop ∧
              ∀ E : Set ((Fin m → ℕ) × (Fin u → Bool)), 0 < ν.real (U ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hU) (U ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E)))

set_option maxHeartbeats 9900000 in
theorem bulkSeparatedThresholdConditionedEigenlineRowsSubsequenceLaw_of_coupling (ordinaryOpen : Bool)
    (hCoupling : BulkSeparatedOrderedBorelCountCoupling.{u} (gaussianBlockBandLaw ordinaryOpen)) :
    BulkSeparatedThresholdConditionedEigenlineRowsSubsequenceLaw.{u} ordinaryOpen := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb _ _ s v μ k left center q b hb hbInv hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (SeparatedOrderedCountGeometry C)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (unitaryBlockConjugation U) = μ n :=
    (measurePreserving_gaussianBlockBandLaw_unitaryBlockConjugation ordinaryOpen U).map_eq
  have hSupport n : ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x :=
    ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives ordinaryOpen (by omega : 0 < W n + 2) (hL n)
  have hGeom := tendsto_separatedOrderedCountGeometryLaw hCoupling hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb
  have hGInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :
      separatedOrderedCountGeometry (s n) (v n) B (unitaryBlockConjugation U A) =
        separatedOrderedCountGeometry (s n) (v n) B A := by
    have hSpec := orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U A)
    refine Prod.ext ?_ ?_
    · funext c j
      change rankedUnfoldedBandSpectrum (s n) (v n c) (unitaryBlockConjugation U A) j =
        rankedUnfoldedBandSpectrum (s n) (v n c) A j
      simp only [rankedUnfoldedBandSpectrum, hSpec]
    · funext c j
      simp only [separatedOrderedCountGeometry, scaledBandWindowCount, hSpec]
  have hRInv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (s n) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) U A
  obtain ⟨t, Q, ht, hQ, hSupp, hCov, hWeak⟩ :=
    exists_orderedSelectedScaledSharedBlockEigenlineRows_with_coincidence_subsequence
      W L hW μ hInv hSupport left hR hRInv hG hGInv hb hbInv hGeom
  refine ⟨t, Q, ht, hQ, hSupp, hCov, hWeak, ?_⟩
  intro Y P ν m u countCenter countWindow r i d c U hU
  exact tendsto_eigenlineRowThresholdLabel_of_weak P Q (hSupp.mono fun _ h ↦ h.1) hWeak
    (continuous_separatedWindowCountReadout countCenter countWindow) r i d

end NHBandPoisson
