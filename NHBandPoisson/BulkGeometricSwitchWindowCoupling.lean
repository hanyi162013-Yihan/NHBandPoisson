module

public import NHBandPoisson.BulkGeometricSwitchTimeTests
public import NHBandPoisson.BulkAffineSwitchWindowCoupling
public import NHBandPoisson.PoissonSwitchIntensity

/-! Poisson ties avoid the null boundaries of countably many windows.
Their associated geometric switch counts agree eventually. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem exists_bandGeometricSwitchWindowCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r)
    {I : Type*} [Countable I] (B : I → Set ℝ) (hB : ∀ i, volume (frontier (B i) ∩ Ioo 0 r) = 0) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ i : I, ∀ᶠ n in atTop, ∀ v : Bool,
        (bandSegmentTieTimes (s n) (z n) r (cutPairView (p.2 n) v) ∩ B i).ncard =
          (segmentNearestTieTimes r p.1.1 ∩ B i).ncard := by
  intro s
  obtain ⟨P,hTarget,hSource,h⟩ := exists_bandAffineSwitchWindowFamilyCoupling
    hOrder hδ hδ' W L hW hL hN hScale z hz (I := Unit)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ r) (fun _ ↦ by simp) (fun _ ↦ hr) (fun _ ↦ B) (fun _ ↦ hB)
  refine ⟨P,hTarget,hSource,h.mono fun p hp ↦ ?_⟩
  simpa only [bandAffineSegmentTieTimes,affineNearestTieTimes_zero_one,bandSegmentTieTimes,segmentNearestTieTimes]
    using hp ()

end NHBandPoisson
