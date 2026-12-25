module

public import NHBandPoisson.PoissonLimitConditional
public import NHBandPoisson.OpenMultipleHitsFromPairAndMoment
public import NHBandPoisson.OpenMarkedPairDensityLocalAverage

/-! Theorem 1.4 from the bulk lower bound, the marked pair
local average estimate, and the ordinary and reference-ring moments. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

/-- The second inverse-mark estimate on rings at the reference scale. -/
def ReferenceRingSecondInverseMarkBound (δ C B : ℝ) : Prop :=
  ∀ W L : ℕ, 0<W → 6≤L → B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      boxMarkedDensity (W := W) (ℓ := L) (fun p ↦ Adjacent p.1.1 p.2.1)
        (boxSpectralInversePowerMark Adjacent 2) z≤ENNReal.ofReal C

theorem exists_poissonDensityAndMultipleHitEstimates_of_pairAverage_and_inverseMoments
    (hPair : ∃ A>0, OpenMarkedPairLocalAverage A)
    (hMoments : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ B≥0, ∃ M : ℕ, 0<M ∧
        OpenSecondInverseMarkBound δ C M ∧ ReferenceRingSecondInverseMarkBound δ C B) :
    ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ B≥0, ∃ D≥0, ∃ M : ℕ,
        ReferenceRingDensityUpper δ C B ∧ OpenBulkDensityUpper δ C M ∧
          OpenDiskMultipleHitBound δ D M := by
  obtain ⟨A,hA,hPair⟩ := hPair
  intro δ hδ hδ'
  obtain ⟨C,hC,B,hB,M,hM,hOpen,hRing⟩ := hMoments (δ/8) (by positivity) (by linarith)
  obtain ⟨D,hD,hHits⟩ := exists_openDiskMultipleHitBound_of_pairAverage_and_inverseMoment
    hδ hδ'.le hA hC hM hPair hOpen
  refine ⟨Real.sqrt (C/Real.pi),Real.sqrt_nonneg _,B,hB,D,hD.le,M,?_,?_,hHits⟩
  · intro W L hW hL hScale z hz
    have h := finiteRingDensity_le_of_inverseMoment (by linarith : δ/8<δ/2)
      hC hW (by omega : 4≤L) (hRing W L hW hL hScale) z hz
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  · intro W ℓ hW hℓ z hz
    exact finiteOpenDensity_le_of_inverseMoment (by linarith : δ/8<δ/2)
      hC hW (hM.trans_le hℓ) (hOpen W ℓ hW hℓ) z hz

theorem theorem1_4_of_pairAverage_and_inverseMoments
    (hLower : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hPair : ∃ A>0, OpenMarkedPairLocalAverage A)
    (hMoments : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ B≥0, ∃ M : ℕ, 0<M ∧
        OpenSecondInverseMarkBound δ C M ∧ ReferenceRingSecondInverseMarkBound δ C B) :
    Theorem1_4 :=
  theorem1_4_of_density_and_multipleHits hLower
    (exists_poissonDensityAndMultipleHitEstimates_of_pairAverage_and_inverseMoments hPair hMoments)

/-- Only the bulk lower bound and the width-uniform second inverse-mark bounds
are needed to conclude the Poisson limit. -/
theorem theorem1_4_of_inverseMoments
    (hLower : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hMoments : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ B≥0, ∃ M : ℕ, 0<M ∧
        OpenSecondInverseMarkBound δ C M ∧ ReferenceRingSecondInverseMarkBound δ C B) :
    Theorem1_4 :=
  theorem1_4_of_pairAverage_and_inverseMoments hLower exists_openMarkedPairLocalAverage hMoments

end NHBandPoisson
