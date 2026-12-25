module

public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipGeometryLaw
public import NHBandPoisson.SeparatedRingOpenBothScaleSpectralEigenlineRowsLimit
public import NHBandPoisson.DistinctBlockOrderedEigenlineProjectorLimit

/-! Distinct selected blocks give independent projector arrays along the
full sequence on the coupled ring and open spectral geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenRankMembershipDistinctBlockEigenlineProjectorLaw : Prop :=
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
          Tendsto (fun n ↦ (μ n).real {x | ¬ Injective (fun j ↦ b n j x)}) atTop (𝓝 0) →
          let hG n := (measurable_spectralGeometryWithRankMembership hMembership).comp
            (measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := W n + 2) (L := L n) (t n) (v n) hB)
          let hR n j := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hM n := (hG n).prodMk (measurable_orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left (hR n) (hb n))
          let Q := observationLaw (independentPlanarPoissonSampleLaw C)
            ((measurable_spectralGeometryWithRankMembership hMembership).comp
              (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB))
          let Y := RingOpenBothScaleRankMembershipGeometry C × (ℕ × ℕ → Fin k → ℂ)
          let P n := observationLaw (μ n) (hM n)
          let ν : ProbabilityMeasure Y := independentEigenlineProjectorRowsWithGeometryLaw Q
          Tendsto P atTop (𝓝 ν) ∧
          ∀ {m p u : ℕ} (counts : Fin m → (Bool × Bool) × C × ℕ)
            (memberships : Fin p → (Bool × Bool) × C × ℕ × ℕ)
            (rs : Fin u → ℕ × ℕ) (i : Fin u → Fin k) (imag : Fin u → Bool),
            (∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) →
            ∀ d : Fin u → ℝ,
              let c := ringOpenSpectralCountMembershipReadout counts memberships
              let label := eigenlineProjectorThresholdLabel c rs i imag d
              let hLabel := measurable_eigenlineProjectorThresholdLabel
                (continuous_ringOpenSpectralCountMembershipReadout counts memberships).measurable rs i imag d
              TendstoUniformly (fun n E ↦ ((P n : Measure Y).map label).real E)
                (fun E ↦ ((ν : Measure Y).map label).real E) atTop ∧
              ∀ E : Set (((Fin m → ℕ) × (Fin p → Bool)) × (Fin u → Bool)), 0 < (ν : Measure Y).real (label ⁻¹' E) →
                (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (label ⁻¹' E)) ∧
                Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
                  (measurable_id.prodMk hLabel) (label ⁻¹' E))
                  atTop (𝓝 (conditionedObservationLaw (ν : Measure Y) (measurable_id.prodMk hLabel) (label ⁻¹' E)))

set_option maxHeartbeats 12000000 in
theorem bulkSeparatedRingOpenRankMembershipDistinctBlockEigenlineProjectorLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u}) :
    BulkSeparatedRingOpenRankMembershipDistinctBlockEigenlineProjectorLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hDistinct hG hR hM Q Y P ν
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  have hGeom := tendsto_ringOpenBothScaleRankMembershipGeometryLaw hCoupling hδ hδ'
    (fun n ↦ W n + 2) L (fun n ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb hMembership
  let rank n j := periodicRadialRankLineIndex (W := W n + 2) (L := L n)
    (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
  have hRankInv n j (V : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      rank n j (unitaryBlockConjugation V x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (t n true (center j)) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) (q j)) V x
  have hGeomInv n (V : BlockUnitaryFamily (W n + 2) (L n)) (x : BandMatrix (W n + 2) (L n)) :
      spectralGeometryWithRankMembership U
        (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B (unitaryBlockConjugation V x)) =
      spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B x) :=
    congrArg (spectralGeometryWithRankMembership U)
      (ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation (t n) (v n) B V x)
  have hWeak : Tendsto P atTop (𝓝 ν) :=
    tendsto_orderedRingOpenSelectedEigenlineProjectorRows_of_distinctBlocks
      W L hW hL ordinaryOpen left hR hRankInv hb hbInv hDistinct hG hGeomInv hGeom
  refine ⟨hWeak, ?_⟩
  intro m p u counts memberships rs i imag hPart d c label hLabel
  exact tendsto_eigenlineProjectorThresholdLabel_of_independentWeak P Q hWeak
    (continuous_ringOpenSpectralCountMembershipReadout counts memberships) rs i imag hPart d

end NHBandPoisson
