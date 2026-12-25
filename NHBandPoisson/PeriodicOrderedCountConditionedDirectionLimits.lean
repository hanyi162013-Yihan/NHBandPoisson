module

public import NHBandPoisson.PeriodicOrderedCountConditionedDirections

/-! The whole spherical or exponential direction array remains independent
of the Poisson marked spectrum conditioned on bounded Borel window counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicOrderedCountConditionedConstantWidthDirectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), ∀ hW : 1 ≤ W, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : ℕ → Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site W (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos hW (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
        Tendsto (fun n ↦ periodicProjectedOrderedCountConditionedDirectionLaw (L := L n) left (s n) (z n) hB C
          (measurable_id : Measurable (id : (Fin W → ℝ) → _))) atTop
          (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
            (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
            (iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W))))

theorem bulkPeriodicOrderedCountConditionedConstantWidthDirectionLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedCountConditionedConstantWidthDirectionLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left m B hB hBb C hPos
  intro _ _ s
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw (fun _ ↦ W) L left s z hB C
    (fun _ ↦ measurable_id) (sphericalSingleAnchorDirectionLaw W) _ hPos
  apply tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' (fun _ ↦ W) L (fun _ ↦ hW)
    hL hN hScale z hz left hB hBb (D := fun _ ↦ id) (fun _ ↦ measurable_id)
  intro k
  have hEq : observationLaw (sphericalFamilyCoordinateShareLaw W k)
      (Measurable.of_eval fun i : Fin k ↦ measurable_id.comp (measurable_pi_apply i)) =
      iidAnchorDirectionPrefixLaw k (sphericalSingleAnchorDirectionLaw W) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (sphericalFamilyCoordinateShareLaw W k).map id = sphericalFamilyCoordinateShareLaw W k
    exact Measure.map_id
  simp_rw [hEq]
  exact tendsto_const_nhds

def BulkPeriodicOrderedCountConditionedGrowingWidthDirectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (d : ℕ) (left : ℕ → Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ periodicProjectedOrderedCountConditionedDirectionLaw (L := L n) left (s n) (z n) hB C
          (measurable_scaledLeadingAnchorShares (W n) d)) atTop
          (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
            (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
            (iidOrderedAnchorDirectionLaw (independentUnitExpAnchorDirectionLaw d))))

theorem bulkPeriodicOrderedCountConditionedGrowingWidthDirectionLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedCountConditionedGrowingWidthDirectionLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz d left m B hB hBb C hPos
  intro _ _ s
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L left s z hB C
    (fun n ↦ measurable_scaledLeadingAnchorShares (W n) d) (independentUnitExpAnchorDirectionLaw d) _ hPos
  apply tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left hB hBb (fun n ↦ measurable_scaledLeadingAnchorShares (W n) d)
  intro k
  exact tendsto_sphericalFamilyScaledLeadingCoordinateShareLaw W hGrow k d

end NHBandPoisson
