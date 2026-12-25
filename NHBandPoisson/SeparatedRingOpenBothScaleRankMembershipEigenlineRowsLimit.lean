module

public import NHBandPoisson.SeparatedRingOpenBothScaleSpectralEigenlineRowsLimit
public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipGeometryLaw

/-! Conditioning on finite count, rank membership, and row threshold labels
is stable under the joint limiting laws on the wraparound deletion coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev RingOpenBothScaleRankMembershipBlockGeometry (C : Type*) (k : ℕ) :=
  RingOpenBothScaleRankMembershipGeometry C × BlockCoincidenceMatrix (Fin k)

def ringOpenCountMembershipReadout {C : Type*} {k m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
    (g : RingOpenBothScaleRankMembershipBlockGeometry C k) : (Fin m → ℕ) × (Fin p → Bool) :=
  ringOpenSpectralCountMembershipReadout counts memberships g.1

theorem continuous_ringOpenCountMembershipReadout {C : Type*} {k m p : ℕ}
    (counts : Fin m → (Bool × Bool) × C × ℕ) (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ) :
    Continuous (ringOpenCountMembershipReadout (k := k) counts memberships) :=
  (continuous_ringOpenSpectralCountMembershipReadout counts memberships).comp continuous_fst

def BulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
      Tendsto (fun n ↦ poissonObservationErrorScale (W n + 2) ((W n + 2) * L n) (2 * R n + 1)) atTop (𝓝 0) →
      (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ (B : C → ℕ → Set ℂ) (hB : ∀ c j, MeasurableSet (B c j)), (∀ c j, Bornology.IsBounded (B c j)) →
        ∀ (U : C → ℕ → Set ℂ) (hMembership : ∀ c j, MeasurableSet (U c j)),
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
        let v n c := z n + a n c / (s n : ℂ)
        let t n (native : Bool) c := if native then
          Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (v n c)) else s n
        let μ n := matrixLaw (W n + 2) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := (measurable_spectralGeometryWithRankMembership hMembership).comp
            (measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := W n + 2) (L := L n) (t n) (v n) hB)
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
              (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hR n) (hb n))))
          let hM n := (hC n).prodMk (measurable_orderedRingOpenSelectedEigenlineRows ordinaryOpen left (hR n) (hb n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw (independentPlanarPoissonSampleLaw C)
              ((measurable_spectralGeometryWithRankMembership hMembership).comp
                (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB)) ∧
            (∀ᵐ x ∂(Q : Measure (RingOpenBothScaleRankMembershipBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
              x.2 ∈ unitGramCovariances (Fin k) ∧
                (x.1.2, x.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) (hM (t n))) atTop
              (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            let Y := RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ → Fin k → ℝ)
            let P n := observationLaw (μ (t n)) (hM (t n))
            let ν : Measure Y := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
            ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
              (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
              (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
              let c := ringOpenCountMembershipReadout (k := k) counts memberships
              let label := eigenlineRowThresholdLabel c r i d
              let hLabel := measurable_eigenlineRowThresholdLabel
                (continuous_ringOpenCountMembershipReadout counts memberships).measurable r i d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map label).real E)
                (fun E ↦ (ν.map label).real E) atTop ∧
              ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < ν.real (label ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (label ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hLabel) (label ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hLabel) (label ⁻¹' E)))

set_option maxHeartbeats 12600000 in
theorem bulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u}) :
    BulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  let act n := unitaryBlockConjugation (W := W n + 2) (L := L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (act n U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hGeom := tendsto_ringOpenBothScaleRankMembershipGeometryLaw hCoupling hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb hMembership
  have hGInv n V x := congrArg (spectralGeometryWithRankMembership U)
    (ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation
      (W := W n + 2) (L := L n) (t n) (v n) B V x)
  let rank n j := periodicRadialRankLineIndex (W := W n + 2) (L := L n) (left j) (t n true (center j)) (v n (center j))
    (rankIndexWithFallback _ (q j))
  have hRankInv n j (U : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      rank n j (act n U x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (t n true (center j)) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) U x
  let dir n := ringOpenSelectedNormalizedDirections ordinaryOpen left (rank n) (b n)
  let marks n := orderedRingOpenSelectedEigenlineRows ordinaryOpen left (rank n) (b n)
  have hDir n : Measurable (dir n) := measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hR n) (hb n)
  have hMarks n : Measurable (marks n) := measurable_orderedRingOpenSelectedEigenlineRows ordinaryOpen left (hR n) (hb n)
  have hOrbit n := ae_ringOpenSelectedNormalizedDirections_and_orderedRows
    (hL n) ordinaryOpen left (rank n) (hRankInv n) (b n) (hbInv n)
  have hDirNorm n := (hOrbit n).mono fun _ h ↦ h.1
  have hRotate n := (hOrbit n).mono fun _ h ↦ h.2
  obtain ⟨subseq, Q, ht, hQ, hSupp, hCov, hWeak⟩ :=
    exists_orderedCoordinateReadout_with_coincidence_subsequence W L hW μ act
      (fun n ↦ measurable_unitaryBlockConjugation_joint) hInv hG hGInv hb hbInv hDir hDirNorm hMarks hRotate hGeom
  refine ⟨subseq, Q, ht, hQ, hSupp, hCov, hWeak, ?_⟩
  intro Y P ν m p u counts memberships r i d c label hLabel
  exact tendsto_eigenlineRowThresholdLabel_of_weak P Q (hSupp.mono fun _ h ↦ h.1) hWeak
    (continuous_ringOpenCountMembershipReadout counts memberships) r i d

end NHBandPoisson
