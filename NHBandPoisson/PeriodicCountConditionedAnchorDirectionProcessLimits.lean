module

public import NHBandPoisson.PeriodicCountConditionedAnchorDirectionProcess

/-! Vague point-process convergence conditional on Borel spectral counts,
for full spherical shares at fixed width and scaled exponential coordinates at growing width. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedConstantWidthAnchorDirectionPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), ∀ hW : 1 ≤ W, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site W (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos hW (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
        Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw W (L n))
          (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
            (measurable_id : Measurable (id : (Fin W → ℝ) → _)))
          (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W) : Measure (ℕ → Fin W → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedConstantWidthAnchorDirectionPointProcessLaw_of_ordered
    (hOrdered : BulkPeriodicOrderedCountConditionedConstantWidthDirectionLaw) :
    BulkPeriodicCountConditionedConstantWidthAnchorDirectionPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left m B hB hBb C hPos
  intro _ _ s
  exact tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw
    (fun _ ↦ W) L hN left s z hB C (fun _ ↦ measurable_id) (sphericalSingleAnchorDirectionLaw W) hPos
    (hOrdered δ hδ hδ' W L hW hL hN hScale z hz (fun _ ↦ left) m B hB hBb C hPos)

def BulkPeriodicCountConditionedGrowingWidthAnchorCoordinatePointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (d : ℕ) (left : Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
          (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
            (measurable_scaledLeadingAnchorShares (W n) d))
          (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw (independentUnitExpAnchorDirectionLaw d) : Measure (ℕ → Fin d → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedGrowingWidthAnchorCoordinatePointProcessLaw_of_ordered
    (hOrdered : BulkPeriodicOrderedCountConditionedGrowingWidthDirectionLaw) :
    BulkPeriodicCountConditionedGrowingWidthAnchorCoordinatePointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz d left m B hB hBb C hPos
  intro _ _ s
  exact tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw W L hN left s z hB C
    (fun n ↦ measurable_scaledLeadingAnchorShares (W n) d) (independentUnitExpAnchorDirectionLaw d) hPos
    (hOrdered δ hδ hδ' W L hW hL hGrow hN hScale z hz d (fun _ ↦ left) m B hB hBb C hPos)

end NHBandPoisson
