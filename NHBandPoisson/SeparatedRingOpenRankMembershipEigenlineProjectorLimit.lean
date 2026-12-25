module

public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipEigenlineRowsLimit
public import NHBandPoisson.OrderedEigenlineProjectorThresholds

/-! Keep all within-block projector entries on the same subsequence
as the coupled Poisson spectra and the spectral membership observations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith
    (property : ∀ (C : Type u) [Countable C] (k : ℕ),
      (ℕ → ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ × ℕ → Fin k → ℂ))) →
      ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2)) →
      Prop) : Prop :=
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
          let hM n := (hC n).prodMk (measurable_orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left (hR n) (hb n))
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
              (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)) ∧
            let P n := observationLaw (μ (t n)) (hM (t n))
            property C k P Q

def BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLaw : Prop :=
  BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith.{u}
    (fun C _ k P Q ↦
      let Y := RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ × ℕ → Fin k → ℂ)
      let ν : Measure Y := orderedGaussianProjectionProjectorGeometryLaw Q
      ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
        (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
        (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
        let c := ringOpenCountMembershipReadout (k := k) counts memberships
        let label := eigenlineRowThresholdLabel c r i d ∘ projectorDiagonalReadout
        let hLabel := (measurable_eigenlineRowThresholdLabel
          (continuous_ringOpenCountMembershipReadout counts memberships).measurable r i d).comp
            continuous_projectorDiagonalReadout.measurable
        TendstoUniformly (fun n E ↦ ((P n : Measure Y).map label).real E)
          (fun E ↦ (ν.map label).real E) atTop ∧
        ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < ν.real (label ⁻¹' E) →
          (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (label ⁻¹' E)) ∧
          Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
            (measurable_id.prodMk hLabel) (label ⁻¹' E))
            atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hLabel) (label ⁻¹' E))))

def BulkSeparatedRingOpenRankMembershipEigenlineProjectorEntryThresholdSubsequenceLaw : Prop :=
  BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith.{u}
    (fun C _ k P Q ↦
      let Y := RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ × ℕ → Fin k → ℂ)
      let ν : Measure Y := orderedGaussianProjectionProjectorGeometryLaw Q
      ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
        (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
        (rs : Fin u → ℕ × ℕ) (i : Fin u → Fin k) (imag : Fin u → Bool),
        (∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) →
        ∀ d : Fin u → ℝ,
          let c := ringOpenCountMembershipReadout (k := k) counts memberships
          let label := eigenlineProjectorThresholdLabel c rs i imag d
          let hLabel := measurable_eigenlineProjectorThresholdLabel
            (continuous_ringOpenCountMembershipReadout counts memberships).measurable rs i imag d
          TendstoUniformly (fun n E ↦ ((P n : Measure Y).map label).real E)
            (fun E ↦ (ν.map label).real E) atTop ∧
          ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < ν.real (label ⁻¹' E) →
            (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (label ⁻¹' E)) ∧
            Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
              (measurable_id.prodMk hLabel) (label ⁻¹' E))
              atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hLabel) (label ⁻¹' E))))

set_option maxHeartbeats 14000000 in
theorem bulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith_of_rows
    (hRows : BulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw.{u})
    {property : ∀ (C : Type u) [Countable C] (k : ℕ),
      (ℕ → ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ × ℕ → Fin k → ℂ))) →
      ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2)) →
      Prop}
    (hProperty : ∀ (C : Type u) [Countable C] (k : ℕ)
      (P : ℕ → ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × (ℕ × ℕ → Fin k → ℂ)))
      (Q : ProbabilityMeasure (RingOpenBothScaleRankMembershipBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
      (∀ᵐ x ∂(Q : Measure (RingOpenBothScaleRankMembershipBlockGeometry C k ×
        GaussianCovarianceCone (Fin k × Fin 2))), x.2 ∈ unitGramCovariances (Fin k)) →
      Tendsto P atTop (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)) → property C k P Q) :
    BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith.{u} property := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  obtain ⟨subseq, Q, ht, hQ, hSupp, hCov, _, _⟩ := hRows δ hδ hδ' W L hL hW hN hScale
    C a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership ordinaryOpen left center q hb hbInv
  let rank n j := periodicRadialRankLineIndex (W := W n + 2) (L := L n)
    (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
  have hRankInv n j (V : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      rank n j (unitaryBlockConjugation V x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (t n true (center j)) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) V x
  let geom n (x : BandMatrix (W n + 2) (L n)) :=
    (spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B x),
      blockCoincidence (fun j ↦ b n j x))
  have hGeomInv n (V : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      geom n (unitaryBlockConjugation V x) = geom n x := by
    refine Prod.ext (congrArg (spectralGeometryWithRankMembership U) ?_) ?_
    · exact ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation (t n) (v n) B V x
    · exact congrArg blockCoincidence (funext fun j ↦ hbInv n j V x)
  have hWeak := tendsto_orderedRingOpenSelectedEigenlineProjectorRows_with_geometry
    (W ∘ subseq) (L ∘ subseq) (hW.comp ht.tendsto_atTop) (fun n ↦ hL (subseq n)) ordinaryOpen left
    (fun n ↦ hR (subseq n)) (fun n ↦ hRankInv (subseq n)) (fun n ↦ hb (subseq n)) (fun n ↦ hbInv (subseq n))
    (fun n ↦ hC (subseq n)) (fun n ↦ hGeomInv (subseq n)) hCov
  exact ⟨subseq, Q, ht, hQ, hSupp, hCov, hWeak, hProperty C k _ Q (hSupp.mono fun _ h ↦ h.1) hWeak⟩

set_option maxHeartbeats 8000000 in
theorem bulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLaw_of_rows
    (hRows : BulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw.{u}) :
    BulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLaw.{u} := by
  apply bulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith_of_rows.{u} hRows
  intro C _ k P Q hQ hWeak Y ν m p u counts memberships r i d c label hLabel
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  exact tendsto_eigenlineProjectorDiagonalThresholdLabel_of_weak P Q hQ hWeak
    (continuous_ringOpenCountMembershipReadout counts memberships) r i d

set_option maxHeartbeats 8000000 in
theorem bulkSeparatedRingOpenRankMembershipEigenlineProjectorEntryThresholdSubsequenceLaw_of_rows
    (hRows : BulkSeparatedRingOpenBothScaleRankMembershipThresholdConditionedEigenlineRowsSubsequenceLaw.{u}) :
    BulkSeparatedRingOpenRankMembershipEigenlineProjectorEntryThresholdSubsequenceLaw.{u} := by
  apply bulkSeparatedRingOpenRankMembershipEigenlineProjectorSubsequenceLawWith_of_rows.{u} hRows
  intro C _ k P Q hQ hWeak Y ν m p u counts memberships rs i imag hPart d c label hLabel
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  exact tendsto_eigenlineProjectorThresholdLabel_of_weak P Q hQ hWeak
    (continuous_ringOpenCountMembershipReadout counts memberships) rs i imag hPart d

end NHBandPoisson
