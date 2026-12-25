module

public import NHBandPoisson.SelectedEigenlinePairedShareLimit
public import NHBandPoisson.PeriodicOrderedSpectralGeometry

/-! Paired same-row eigenline shares at any two selected radial ranks
have joint Gaussian-square subsequential limits with the Poisson geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicPairedEigenlineShareSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 2) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 2) ((W n + 2) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 2) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (by omega) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 2) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 2) (z n))
      ∀ (left left' : Bool) (q q' : ℕ)
        {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n)),
        (∀ n U x, b n (unitaryBlockConjugation U x) = b n x) → ∀ i : ∀ n, Fin (W n + 2),
        let hG n := measurable_periodicOrderedSpectralGeometry (W := W n + 2) (L := L n) (s n) (z n)
        let hR n := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
          left (s n) (z n) (rankIndexWithFallback _ q)
        let hR' n := measurable_periodicRadialRankLineIndex (W := W n + 2) (L := L n)
          left' (s n) (z n) (rankIndexWithFallback _ q')
        ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure ((ℕ → ℂ) × ℝ)), StrictMono t ∧
          Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSpectralGeometry ∧
          (∀ᵐ a ∂(Q : Measure ((ℕ → ℂ) × ℝ)), a.2 ∈ Icc (0 : ℝ) 1) ∧
          Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n)))
            ((hG (t n)).prodMk (measurable_selectedPairedBlockOverlap left left' (hR (t n)) (hR' (t n)) (hb (t n)))))
            atTop (𝓝 Q) ∧
          Tendsto (fun n ↦ observationLaw (matrixLaw (W (t n) + 2) (L (t n)))
            ((hG (t n)).prodMk
              (measurable_selectedScaledPairedCoordinateShare left left' (hR (t n)) (hR' (t n)) (hb (t n)) (i (t n)))))
            atTop (𝓝 (gaussianPairedShareWithGeometryLaw Q))

set_option maxHeartbeats 3500000 in
theorem bulkPeriodicPairedEigenlineShareSubsequenceLaw_of_orderedProfiles
    (hProfile : BulkPeriodicOrderedSampledAnchorProfileLaw) : BulkPeriodicPairedEigenlineShareSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz _ _ s left left' q q' b hb hbInv i hG hR hR'
  let := upgradeIsCompletelyMetrizable (ℕ → ℂ)
  let μ n := matrixLaw (W n + 2) (L n)
  have hInv n (U : BlockUnitaryFamily (W n + 2) (L n)) : (μ n).map (unitaryBlockConjugation U) = μ n :=
    (measurePreserving_unitaryBlockConjugation U).map_eq
  have hSupport n : ∀ᵐ A ∂μ n, HasPositiveOrientedBlockRepresentatives A :=
    ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives false (by omega : 0 < W n + 2) (hL n)
  have hGeom := tendsto_periodicOrderedSpectralGeometryLaw hProfile hδ hδ' (fun n ↦ W n + 2) L
    (fun n ↦ by omega) hL hN hScale z hz
  have hGInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) := periodicOrderedSpectralGeometry_unitary (s n) (z n) U A
  have hRInv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) := periodicRadialRankLineIndex_unitaryBlockConjugation left (s n) (z n)
    (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) q) U A
  have hR'Inv n (U : BlockUnitaryFamily (W n + 2) (L n)) (A : BandMatrix (W n + 2) (L n)) := periodicRadialRankLineIndex_unitaryBlockConjugation left' (s n) (z n)
    (rankIndexWithFallback (Fintype.card (Site (W n + 2) (L n))) q') U A
  exact exists_selectedScaledPairedCoordinateShare_subsequence_of_geometry W L hW μ hInv hSupport
    left left' hR hR' hRInv hR'Inv hG hGInv hb hbInv i hGeom

end NHBandPoisson
