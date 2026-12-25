module

public import NHBandPoisson.BulkAffineGeometricSwitchTimes

/-! For a fixed positive unfolded real segment, all geometric switch
times converge on the original ring and open cut coupling. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem ae_bandGeometricSwitchTime_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) :
  ∀ᵐ p ∂P, ∃ E : Set ℕ, E.Finite ∧
    ∃ T : E → ℝ, ∃ F : ℕ → Bool → E → ℝ,
      segmentNearestTieTimes r p.1.1 = range T ∧ Injective T ∧
      (∀ view, Tendsto (fun n ↦ F n view) atTop (𝓝 T)) ∧
      ∀ᶠ n in atTop, ∀ v : Bool, Injective (F n v) ∧
        nearestTieTimes (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)) ∩ Ioo 0 r =
          range (F n v) := by
  have h := ae_bandAffineGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS 0 1 (by simp) hr
  simpa only [affineNearestTieTimes_zero_one,bandAffineSegmentTieTimes,segmentNearestTieTimes] using h

theorem exists_bandGeometricSwitchTimeCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∃ E : Set ℕ, E.Finite ∧
        ∃ T : E → ℝ, ∃ F : ℕ → Bool → E → ℝ,
          segmentNearestTieTimes r p.1.1 = range T ∧ Injective T ∧
          (∀ view, Tendsto (fun n ↦ F n view) atTop (𝓝 T)) ∧
          ∀ᶠ n in atTop, ∀ v : Bool, Injective (F n v) ∧
            nearestTieTimes (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)) ∩ Ioo 0 r =
              range (F n v) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  exact ⟨P,hTarget,hSource,ae_bandGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS hr⟩

end NHBandPoisson
