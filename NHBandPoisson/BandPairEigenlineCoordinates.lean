module

public import NHBandPoisson.BandPairChosenChart
public import NHBandPoisson.IndexedPinnedPairCoordinates

/-! Regular ordered eigenpairs choose a full-rank chart for any
block support containing the diagonal. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem exists_bandPairChosenChart_of_indexedRegular (S : BandPairSupport ℓ)
    (A : BandMatrix W ℓ) (hSupp : ∀ a b, ¬S.adjacent a.1 b.1 → A a b=0)
    (i : Site W ℓ) {j k : Fin (Fintype.card (Site W ℓ))} (hjk : j≠k)
    (hJ : (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ)
    (hK : (orderedEigenvalues A k,A)∈boxSpectralRegularSet W ℓ) :
    ∃ q : BandPairPivots S W, bandPinnedPairVector i (pinnedCoordinates i (indexedRightEigenpair j A),
      pinnedCoordinates i (indexedRightEigenpair k A))∈bandPairChosenChart q := by
  let x := pinnedCoordinates i (indexedRightEigenpair j A)
  let y := pinnedCoordinates i (indexedRightEigenpair k A)
  let v := pinnedVector i x
  let w := pinnedVector i y
  obtain ⟨hx,hxE⟩ := indexedPinnedCoordinates_spec_of_regular A i j hJ
  obtain ⟨hy,hyE⟩ := indexedPinnedCoordinates_spec_of_regular A i k hK
  have hN : x i≠y i := by
    change pinnedCoordinates i (indexedRightEigenpair j A) i ≠ pinnedCoordinates i (indexedRightEigenpair k A) i
    rw [pinnedCoordinates_at_pin,pinnedCoordinates_at_pin]
    exact (orderedEigenvalues_injective_of_separable hJ.1).ne hjk
  apply exists_bandPairChosenChart
  have hQ (r : Site W ℓ) := exists_block_twoRowPivotDet_ne_zero S.adjacent S.diagonal A hSupp
    v w (x i) (y i) hN hxE hyE r (hx r) (hy r)
  choose q hq using hQ
  exact ⟨⟨q⟩,hq⟩

end NHBandPoisson
