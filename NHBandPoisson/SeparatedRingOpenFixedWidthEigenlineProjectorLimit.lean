module

public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipGeometryLaw
public import NHBandPoisson.SeparatedRingOpenBothScaleSpectralEigenlineRowsLimit
public import NHBandPoisson.FixedWidthEigenlineProjectorMarginal

/-! The coupled Poisson limit with full projector marks at any fixed
positive bandwidth, including width one. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenRankMembershipFixedWidthEigenlineProjectorSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ d : ℕ, ∀ L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ (d + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (d + 1) ((d + 1) * L n)) atTop (𝓝 0) →
    ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
      Tendsto (fun n ↦ poissonObservationErrorScale (d + 1) ((d + 1) * L n) (2 * R n + 1)) atTop (𝓝 0) →
      (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∀ (B : C → ℕ → Set ℂ) (hB : ∀ c j, MeasurableSet (B c j)), (∀ c j, Bornology.IsBounded (B c j)) →
        ∀ (U : C → ℕ → Set ℂ) (hMembership : ∀ c j, MeasurableSet (U c j)),
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (d + 1) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((d + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 1) (z n))
        let v n c := z n + a n c / (s n : ℂ)
        let t n (native : Bool) c := if native then
          Real.sqrt (((((d + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (d + 1) (v n c)) else s n
        let μ n := matrixLaw (d + 1) (L n)
        ∀ {k : ℕ} (ordinaryOpen left : Fin k → Bool) (center : Fin k → C) (q : Fin k → ℕ)
          {b : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j)),
          (∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x) →
          let hG n := (measurable_spectralGeometryWithRankMembership hMembership).comp
            (measurable_ringOpenBothScaleSeparatedSpectralGeometry (W := d + 1) (L := L n) (t n) (v n) hB)
          let hR n j := measurable_periodicRadialRankLineIndex (W := d + 1) (L := L n)
            (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
          let hD n := (hG n).prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left (hR n) (hb n))
          let hM n := (hG n).prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left (hR n) (hb n))
          let X := RingOpenBothScaleRankMembershipGeometry C
          let P := observationLaw (independentPlanarPoissonSampleLaw C)
            ((measurable_spectralGeometryWithRankMembership hMembership).comp
              (measurable_ringOpenBothScaleSeparatedPoissonSpectralGeometry hB))
          (∀ j : Fin k, Tendsto (fun n ↦ (observationLaw (μ n) (hM n)).map (fun p ↦ (p.1, fun rs ↦ p.2 rs j)))
            atTop (𝓝 (sphericalProjectorWithGeometryLaw (d + 1) P))) ∧
          ∃ (v : ℕ → ℕ) (Q : ProbabilityMeasure (X × FixedWidthProjectorState (d + 1) k)),
            StrictMono v ∧ Q.map Prod.fst = P ∧
            (∀ᵐ x ∂(Q : Measure (X × FixedWidthProjectorState (d + 1) k)),
              x.2 ∈ fixedWidthUnitProjectorStates (d + 1) k) ∧
            Tendsto (fun n ↦ observationLaw (μ (v n)) (hD (v n))) atTop (𝓝 Q) ∧
            Tendsto (fun n ↦ observationLaw (μ (v n)) (hM (v n))) atTop
              (𝓝 (fixedWidthEigenlineProjectorWithGeometryLaw Q))

set_option maxHeartbeats 12000000 in
theorem bulkSeparatedRingOpenRankMembershipFixedWidthEigenlineProjectorSubsequenceLaw_of_coupling
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u}) :
    BulkSeparatedRingOpenRankMembershipFixedWidthEigenlineProjectorSubsequenceLaw.{u} := by
  intro δ hδ hδ' d L hL hN hScale C _ a R hR₀ hA hGrowth hSep z hz B hB hBb U hMembership
    _ _ s v t μ k ordinaryOpen left center q b hb hbInv hG hR hD hM X P
  let := upgradeIsCompletelyMetrizable (RingOpenBothScaleRankMembershipGeometry C)
  have hGeom := tendsto_ringOpenBothScaleRankMembershipGeometryLaw hCoupling hδ hδ'
    (fun _ ↦ d + 1) L (fun _ ↦ by omega) hL hN hScale a R hR₀ hA hGrowth hSep z hz hB hBb hMembership
  let rank n j := periodicRadialRankLineIndex (W := d + 1) (L := L n)
    (left j) (t n true (center j)) (v n (center j)) (rankIndexWithFallback _ (q j))
  have hRankInv n j (V : BlockUnitaryFamily (d + 1) (L n)) (x : BandMatrix (d + 1) (L n)) :
      rank n j (unitaryBlockConjugation V x) = rank n j x :=
    periodicRadialRankLineIndex_unitaryBlockConjugation (left j) (t n true (center j)) (v n (center j))
      (rankIndexWithFallback (Fintype.card (Site (d + 1) (L n))) (q j)) V x
  have hGeomInv n (V : BlockUnitaryFamily (d + 1) (L n)) (x : BandMatrix (d + 1) (L n)) :
      spectralGeometryWithRankMembership U
        (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B (unitaryBlockConjugation V x)) =
      spectralGeometryWithRankMembership U (ringOpenBothScaleSeparatedSpectralGeometry (t n) (v n) B x) :=
    congrArg (spectralGeometryWithRankMembership U)
      (ringOpenBothScaleSeparatedSpectralGeometry_unitaryBlockConjugation (t n) (v n) B V x)
  exact ⟨tendsto_fixedWidthRingOpenEigenlineProjector_eigenline L hL ordinaryOpen left
    hR hRankInv hb hbInv hG hGeomInv hGeom, exists_fixedWidthRingOpenEigenlineProjector_subsequence
      L hL ordinaryOpen left hR hRankInv hb hbInv hG hGeomInv hGeom⟩

end NHBandPoisson
