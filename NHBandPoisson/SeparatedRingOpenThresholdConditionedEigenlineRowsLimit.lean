module

public import NHBandPoisson.RingOpenEigenlineRowReadout
public import NHBandPoisson.OrderedEigenlineRowThresholds

/-! Select eigenline rows jointly from the ring and its wraparound
deletion. Their limiting conditional Gram law shares the block
rotation across the two ensembles. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev RingOpenSeparatedBlockGeometry (C : Type*) (k : ℕ) :=
  RingOpenSeparatedCountGeometry C × BlockCoincidenceMatrix (Fin k)

def ringOpenWindowCountReadout {C : Type*} {k m : ℕ} (b : Fin m → Bool) (c : Fin m → C) (w : Fin m → ℕ)
    (g : RingOpenSeparatedBlockGeometry C k) : Fin m → ℕ :=
  fun j ↦ (g.1 (b j)).2 (c j) (w j)

theorem continuous_ringOpenWindowCountReadout {C : Type*} {k m : ℕ}
    (b : Fin m → Bool) (c : Fin m → C) (w : Fin m → ℕ) :
    Continuous (ringOpenWindowCountReadout (k := k) b c w) :=
  continuous_pi fun j ↦ (continuous_apply (w j)).comp
    ((continuous_apply (c j)).comp (continuous_snd.comp ((continuous_apply (b j)).comp continuous_fst)))

def BulkSeparatedRingOpenThresholdConditionedEigenlineRowsSubsequenceLaw : Prop :=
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
        let μ n := matrixLaw (W n + 2) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := measurable_ringOpenSeparatedCountGeometry (W := W n + 2) (L := L n) (s n) (v n) hB
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (s n) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
              (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hR n) (hb n))))
          let hM n := (hC n).prodMk (measurable_orderedRingOpenSelectedEigenlineRows ordinaryOpen left (hR n) (hb n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (RingOpenSeparatedBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw (independentPlanarPoissonSampleLaw C)
              (measurable_ringOpenSeparatedPoissonGeometry hB) ∧
            (∀ᵐ x ∂(Q : Measure (RingOpenSeparatedBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
              x.2 ∈ unitGramCovariances (Fin k) ∧
                (x.1.2, x.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) (hM (t n))) atTop
              (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            let Y := RingOpenSeparatedBlockGeometry C k × (ℕ → Fin k → ℝ)
            let P n := observationLaw (μ (t n)) (hM (t n))
            let ν : Measure Y := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
            ∀ {m u : ℕ} (countView : Fin m → Bool) (countCenter : Fin m → C) (countWindow : Fin m → ℕ)
              (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
              let c := ringOpenWindowCountReadout (k := k) countView countCenter countWindow
              let U := eigenlineRowThresholdLabel c r i d
              let hU := measurable_eigenlineRowThresholdLabel
                (continuous_ringOpenWindowCountReadout countView countCenter countWindow).measurable r i d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
                (fun E ↦ (ν.map U).real E) atTop ∧
              ∀ E : Set ((Fin m → ℕ) × (Fin u → Bool)), 0 < ν.real (U ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hU) (U ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E)))

set_option maxHeartbeats 12600000 in
theorem bulkSeparatedRingOpenThresholdConditionedEigenlineRowsSubsequenceLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenOrderedBorelCountCoupling.{u}) :
    BulkSeparatedRingOpenThresholdConditionedEigenlineRowsSubsequenceLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb
    _ _ s v μ k ordinaryOpen left center q b hb hbInv hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (RingOpenSeparatedCountGeometry C)
  let act n := unitaryBlockConjugation (W := W n + 2) (L := L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (act n U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hSupport n := ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView
    (by omega : 0 < W n + 2) (hL n)
  have hGeom := tendsto_ringOpenSeparatedCountGeometryLaw hCoupling hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb
  have hGInv n := ringOpenSeparatedCountGeometry_unitaryBlockConjugation
    (W := W n + 2) (L := L n) (s n) (v n) B
  let rank n j := periodicRadialRankLineIndex (W := W n + 2) (L := L n) (left j) (s n) (v n (center j))
    (rankIndexWithFallback _ (q j))
  have hRankInv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      rank n j (act n U x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (s n) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) U x
  let dir n := ringOpenSelectedNormalizedDirections ordinaryOpen left (rank n) (b n)
  let marks n := orderedRingOpenSelectedEigenlineRows ordinaryOpen left (rank n) (b n)
  have hDir n : Measurable (dir n) := measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hR n) (hb n)
  have hMarks n : Measurable (marks n) := measurable_orderedRingOpenSelectedEigenlineRows ordinaryOpen left (hR n) (hb n)
  have hDirNorm n : ∀ᵐ x ∂μ n, ∀ j, directionLengthSq (dir n x j) = 1 :=
    (hSupport n).mono fun _ hx j ↦ directionLengthSq_ringOpenSelectedNormalizedDirections_eq_one
      ordinaryOpen left (rank n) (b n) hx j
  have hRotate n : ∀ᵐ x ∂μ n, ∀ U (r : Fin (W n + 2)) j,
      marks n (act n U x) r.val j = ((W n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare
        (dir n x j) r (U (b n j x)) :=
    (hSupport n).mono fun _ hx U r j ↦ orderedRingOpenSelectedEigenlineRows_unitaryBlockConjugation
      ordinaryOpen left (rank n) (hRankInv n) (b n) (hbInv n) hx U r j
  obtain ⟨t, Q, ht, hQ, hSupp, hCov, hWeak⟩ :=
    exists_orderedCoordinateReadout_with_coincidence_subsequence W L hW μ act
      (fun n ↦ measurable_unitaryBlockConjugation_joint) hInv hG hGInv hb hbInv hDir hDirNorm hMarks hRotate hGeom
  refine ⟨t, Q, ht, hQ, hSupp, hCov, hWeak, ?_⟩
  intro Y P ν m u countView countCenter countWindow r i d c U hU
  exact tendsto_eigenlineRowThresholdLabel_of_weak P Q (hSupp.mono fun _ h ↦ h.1) hWeak
    (continuous_ringOpenWindowCountReadout countView countCenter countWindow) r i d

end NHBandPoisson
