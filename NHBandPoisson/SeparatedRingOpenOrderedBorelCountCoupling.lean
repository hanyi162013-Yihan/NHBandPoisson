module

public import NHBandPoisson.SeparatedRingOpenBothScaleOrderedBorelCountCoupling

/-! The original ring and its wraparound deletion can be coupled jointly
to ordered Poisson spectra and countably many prescribed Borel counts
at every center. The two ensembles share the Poisson sample at each center. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkSeparatedRingOpenOrderedBorelCountCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (B : C → ℕ → Set ℂ), (∀ c j, MeasurableSet (B c j)) → (∀ c j, Bornology.IsBounded (B c j)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let v n c := z n + a n c / (s n : ℂ)
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
            (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
              (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P, ∀ b : Bool, Tendsto
              (fun n ↦ separatedOrderedCountGeometry (s n) (v n) B (cutPairView (p.2 n) b))
              atTop (𝓝 (separatedPoissonOrderedCountGeometry B p.1.1))

set_option maxHeartbeats 11000000 in
theorem bulkSeparatedRingOpenOrderedBorelCountCoupling_of_counts
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkSeparatedRingOpenOrderedBorelCountCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz B hB hBb s v
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    bulkSeparatedRingOpenBothScaleOrderedBorelCountCoupling_of_counts hCount hLower
      δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz B hB hBb
  exact ⟨P, hTarget, hSource, hPair, hAS.mono fun _ hp b ↦ hp b false⟩

end NHBandPoisson
