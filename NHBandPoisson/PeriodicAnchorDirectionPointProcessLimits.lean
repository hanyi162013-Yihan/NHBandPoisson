module

public import NHBandPoisson.PeriodicAnchorDirectionPointProcess

/-! The point process of eigenvalues with anchor and direction marks has
the independently marked Poisson limit in both width regimes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicConstantWidthAnchorDirectionPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), ∀ hW : 1 ≤ W, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site W (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos hW (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw W (L n))
        (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
          (measurable_id : Measurable (id : (Fin W → ℝ) → _)))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W) : Measure (ℕ → Fin W → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicConstantWidthAnchorDirectionPointProcessLaw_of_ordered
    (hOrdered : BulkPeriodicOrderedAnchorConstantWidthDirectionLaw) :
    BulkPeriodicConstantWidthAnchorDirectionPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left
  intro _ _ s
  exact tendsto_periodicAnchorDirectionPointProcessLaw (fun _ ↦ W) L hN left s z
    (fun _ ↦ measurable_id) (sphericalSingleAnchorDirectionLaw W)
    (hOrdered δ hδ hδ' W L hW hL hN hScale z hz (fun _ ↦ left))

def BulkPeriodicGrowingWidthAnchorCoordinatePointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (d : ℕ) (left : Bool),
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
          (measurable_scaledLeadingAnchorShares (W n) d))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw (independentUnitExpAnchorDirectionLaw d) : Measure (ℕ → Fin d → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicGrowingWidthAnchorCoordinatePointProcessLaw_of_ordered
    (hOrdered : BulkPeriodicOrderedAnchorGrowingWidthCoordinateLaw) :
    BulkPeriodicGrowingWidthAnchorCoordinatePointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz d left
  intro _ _ s
  exact tendsto_periodicAnchorDirectionPointProcessLaw W L hN left s z
    (fun n ↦ measurable_scaledLeadingAnchorShares (W n) d) (independentUnitExpAnchorDirectionLaw d)
    (hOrdered δ hδ hδ' W L hW hL hGrow hN hScale z hz d (fun _ ↦ left))

end NHBandPoisson
