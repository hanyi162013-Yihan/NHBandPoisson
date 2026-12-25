module

public import NHBandPoisson.ScaledSphericalShareLimit

/-! The direction marks have a spherical law at fixed width and
independent scaled exponential coordinate laws at growing width. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

def BulkPeriodicConstantWidthAnchorDirectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), 1 ≤ W → ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Function.Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site W (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
          Tendsto (fun n ↦ periodicProjectedRadialAnchorDirectionLaw left (s n) (z n) (r n)
            (measurable_id : Measurable (id : (Fin k → Fin W → ℝ) → _))) atTop
            (𝓝 ((poissonRadialFamilyMarkLaw q).prod (observationLaw (sphericalFamilyCoordinateShareLaw W k) measurable_id)))

theorem bulkPeriodicConstantWidthAnchorDirectionLaw_of_variation
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) (hVar : BulkPeriodicRadialAnchorDirectionVariation) :
    BulkPeriodicConstantWidthAnchorDirectionLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left
  exact tendsto_periodicProjectedRadialAnchorDirectionLaw hWeak hVar hδ hδ' (fun _ ↦ W) L (fun _ ↦ hW)
    hL hN hScale z hz q hq r hr left (D := fun _ ↦ id) (fun _ ↦ measurable_id) tendsto_const_nhds

def BulkPeriodicGrowingWidthAnchorCoordinateLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k m : ℕ) (q : Fin k → ℕ), Function.Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ periodicProjectedRadialAnchorDirectionLaw left (s n) (z n) (r n)
            (measurable_scaledLeadingCoordinateShares (W n) k m)) atTop
            (𝓝 ((poissonRadialFamilyMarkLaw q).prod (independentUnitExpFamilyLaw k m)))

theorem bulkPeriodicGrowingWidthAnchorCoordinateLaw_of_variation
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) (hVar : BulkPeriodicRadialAnchorDirectionVariation) :
    BulkPeriodicGrowingWidthAnchorCoordinateLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz k m q hq r hr left
  exact tendsto_periodicProjectedRadialAnchorDirectionLaw hWeak hVar hδ hδ' W L hW hL hN hScale z hz
    q hq r hr left (fun n ↦ measurable_scaledLeadingCoordinateShares (W n) k m)
    (tendsto_sphericalFamilyScaledLeadingCoordinateShareLaw W hGrow k m)

end NHBandPoisson
