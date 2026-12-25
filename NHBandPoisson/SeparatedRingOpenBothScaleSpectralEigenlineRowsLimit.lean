module

public import NHBandPoisson.RingOpenEigenlineRowReadout
public import NHBandPoisson.SeparatedRingOpenBothScaleSpectralGeometryLaw
public import NHBandPoisson.PlanarVaguePolish
public import NHBandPoisson.OrderedEigenlineRowThresholds

/-! The limiting eigenline rows, vague point configurations, ordered spectra,
and all Borel count coordinates can be observed jointly. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation {C : Type*} {W L : ℕ}
    (t : Bool → C → ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (U : BlockUnitaryFamily W L) (x : BandMatrix W L) :
    ringOpenBothScaleSeparatedSpectralGeometry t v B (unitaryBlockConjugation U x) =
      ringOpenBothScaleSeparatedSpectralGeometry t v B x := by
  funext p
  unfold ringOpenBothScaleSeparatedSpectralGeometry
  rw [cutPairView_unitaryBlockConjugation]
  let y := cutPairView x p.1
  refine Prod.ext ?_ (locallyUnfoldedSeparatedOrderedCountGeometry_unitaryBlockConjugation (t p.2) v B U y)
  funext c
  have hSpec := orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U y)
  change jointScaledBandConfiguration (t p.2) v (unitaryBlockConjugation U y) c =
    jointScaledBandConfiguration (t p.2) v y c
  simp only [jointScaledBandConfiguration, hSpec]

abbrev RingOpenBothScaleSpectralBlockGeometry (C : Type*) (k : ℕ) :=
  RingOpenBothScaleSeparatedSpectralGeometry C × BlockCoincidenceMatrix (Fin k)

def ringOpenBothScaleSpectralWindowCountReadout {C : Type*} {k m : ℕ} (b native : Fin m → Bool) (c : Fin m → C) (w : Fin m → ℕ)
    (g : RingOpenBothScaleSpectralBlockGeometry C k) : Fin m → ℕ :=
  fun j ↦ (g.1 (b j, native j)).2.2 (c j) (w j)

theorem continuous_ringOpenBothScaleSpectralWindowCountReadout {C : Type*} {k m : ℕ}
    (b native : Fin m → Bool) (c : Fin m → C) (w : Fin m → ℕ) :
    Continuous (ringOpenBothScaleSpectralWindowCountReadout (k := k) b native c w) :=
  continuous_pi fun j ↦ (continuous_apply (w j)).comp
    ((continuous_apply (c j)).comp
      ((continuous_snd.comp continuous_snd).comp ((continuous_apply (b j, native j)).comp continuous_fst)))

def BulkSeparatedRingOpenBothScaleSpectralThresholdConditionedEigenlineRowsSubsequenceLaw : Prop :=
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
        let t n (native : Bool) c := if native then
          Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (v n c)) else s n
        let μ n := matrixLaw (W n + 2) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := W n + 2) (L := L n) (t n) (v n) hB
          let hC n := (hG n).prodMk (measurable_blockCoincidence (hb n))
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hK n := (continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
            (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
              (measurable_conjugateBlockDirections (measurable_ringOpenSelectedNormalizedDirections ordinaryOpen left (hR n) (hb n))))
          let hM n := (hC n).prodMk (measurable_orderedRingOpenSelectedEigenlineRows ordinaryOpen left (hR n) (hb n))
          ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (RingOpenBothScaleSpectralBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
            StrictMono t ∧
            Q.map (fun p ↦ p.1.1) = observationLaw (independentPlanarPoissonSampleLaw C)
              (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB) ∧
            (∀ᵐ x ∂(Q : Measure (RingOpenBothScaleSpectralBlockGeometry C k × GaussianCovarianceCone (Fin k × Fin 2))),
              x.2 ∈ unitGramCovariances (Fin k) ∧
                (x.1.2, x.2) ∈ compatibleBlockCoincidenceCovariance (Fin k)) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) ((hC (t n)).prodMk (hK (t n)))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (t n)) (hM (t n))) atTop
              (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) ∧
            let Y := RingOpenBothScaleSpectralBlockGeometry C k × (ℕ → Fin k → ℝ)
            let P n := observationLaw (μ (t n)) (hM (t n))
            let ν : Measure Y := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
            ∀ {m u : ℕ} (countView countNative : Fin m → Bool) (countCenter : Fin m → C) (countWindow : Fin m → ℕ)
              (r : Fin u → ℕ) (i : Fin u → Fin k) (d : Fin u → ℝ),
              let c := ringOpenBothScaleSpectralWindowCountReadout (k := k) countView countNative countCenter countWindow
              let U := eigenlineRowThresholdLabel c r i d
              let hU := measurable_eigenlineRowThresholdLabel
                (continuous_ringOpenBothScaleSpectralWindowCountReadout countView countNative countCenter countWindow).measurable r i d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
                (fun E ↦ (ν.map U).real E) atTop ∧
              ∀ E : Set ((Fin m → ℕ) × (Fin u → Bool)), 0 < ν.real (U ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hU) (U ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E)))

set_option maxHeartbeats 12600000 in
theorem bulkSeparatedRingOpenBothScaleSpectralThresholdConditionedEigenlineRowsSubsequenceLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling.{u}) :
    BulkSeparatedRingOpenBothScaleSpectralThresholdConditionedEigenlineRowsSubsequenceLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hG hC hR hK hM
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleSeparatedSpectralGeometry C)
  let act n := unitaryBlockConjugation (W := W n + 2) (L := L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (act n U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hGeom := tendsto_ringOpenBothScaleSeparatedSpectralGeometryLaw hCoupling hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb
  have hGInv n := ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation
    (W := W n + 2) (L := L n) (t n) (v n) B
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
  intro Y P ν m u countView countNative countCenter countWindow r i d c U hU
  exact tendsto_eigenlineRowThresholdLabel_of_weak P Q (hSupp.mono fun _ h ↦ h.1) hWeak
    (continuous_ringOpenBothScaleSpectralWindowCountReadout countView countNative countCenter countWindow) r i d

end NHBandPoisson
