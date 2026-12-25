module

public import NHBandPoisson.SphericalCoordinatePoissonLimit
public import NHBandPoisson.PeriodicAnchorMaximumPointProcess

/-! Full spherical extreme-coordinate processes converge independently at
every spectral rank, jointly with the sampled-anchor profile process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_sphericalExtremeCoordinatePrefixLaw (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦
        (continuous_centeredSphericalCoordinateProcess (W n)).measurable.comp (measurable_pi_apply i))) atTop
      (𝓝 (iidAnchorDirectionPrefixLaw m extremeCoordinatePoissonLaw)) := by
  let : MetricSpace ExtremeCoordinateProcess := metrizableSpaceMetric _
  exact tendsto_projectedSphericalDirectionPrefixLaw W
    (fun n ↦ (continuous_centeredSphericalCoordinateProcess (W n)).measurable)
    (tendsto_centeredSphericalCoordinateProcessLaw.comp hW) m

def BulkPeriodicOrderedAnchorExtremeCoordinateLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : ℕ → Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) left (s n) (z n)
        (continuous_centeredSphericalCoordinateProcess (W n)).measurable) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw extremeCoordinatePoissonLaw)))

theorem bulkPeriodicOrderedAnchorExtremeCoordinateLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedAnchorExtremeCoordinateLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left
  let : MetricSpace ExtremeCoordinateProcess := metrizableSpaceMetric _
  exact tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left (fun n ↦ (continuous_centeredSphericalCoordinateProcess (W n)).measurable)
    (tendsto_sphericalExtremeCoordinatePrefixLaw W hGrow)

def BulkPeriodicOrderedCountConditionedAnchorExtremeCoordinateLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : ℕ → Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ periodicProjectedOrderedCountConditionedDirectionLaw (L := L n) left (s n) (z n) hB C
          (continuous_centeredSphericalCoordinateProcess (W n)).measurable) atTop
          (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
            (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
            (iidOrderedAnchorDirectionLaw extremeCoordinatePoissonLaw)))

theorem bulkPeriodicOrderedCountConditionedAnchorExtremeCoordinateLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedCountConditionedAnchorExtremeCoordinateLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left m B hB hBb C hPos
  intro _ _ s
  let : MetricSpace ExtremeCoordinateProcess := metrizableSpaceMetric _
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L left s z hB C
    (fun n ↦ (continuous_centeredSphericalCoordinateProcess (W n)).measurable) extremeCoordinatePoissonLaw _ hPos
  exact tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left hB hBb (fun n ↦ (continuous_centeredSphericalCoordinateProcess (W n)).measurable)
    (tendsto_sphericalExtremeCoordinatePrefixLaw W hGrow)

end NHBandPoisson
