module

public import NHBandPoisson.SphericalParticipationExtremeJointLaw
public import NHBandPoisson.PeriodicAnchorMaximumPointProcess

/-! The Gaussian participation fluctuation and the full extreme-coordinate
process are independent in the joint spherical mark limit at each spectral rank. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_sphericalParticipationExtremePrefixLaw (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦
        (continuous_sphericalParticipationExtreme (W n)).measurable.comp (measurable_pi_apply i))) atTop
      (𝓝 (iidAnchorDirectionPrefixLaw m participationExtremeLimitLaw)) := by
  let : MetricSpace (ℝ × ExtremeCoordinateProcess) := metrizableSpaceMetric _
  exact tendsto_projectedSphericalDirectionPrefixLaw W
    (fun n ↦ (continuous_sphericalParticipationExtreme (W n)).measurable)
    (tendsto_sphericalParticipationExtremeLaw.comp hW) m

def BulkPeriodicOrderedAnchorParticipationExtremeLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : ℕ → Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) left (s n) (z n)
        (continuous_sphericalParticipationExtreme (W n)).measurable) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw participationExtremeLimitLaw)))

theorem bulkPeriodicOrderedAnchorParticipationExtremeLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedAnchorParticipationExtremeLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left
  let : MetricSpace (ℝ × ExtremeCoordinateProcess) := metrizableSpaceMetric _
  exact tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left (fun n ↦ (continuous_sphericalParticipationExtreme (W n)).measurable)
    (tendsto_sphericalParticipationExtremePrefixLaw W hGrow)

def BulkPeriodicOrderedCountConditionedAnchorParticipationExtremeLaw : Prop :=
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
          (continuous_sphericalParticipationExtreme (W n)).measurable) atTop
          (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
            (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
            (iidOrderedAnchorDirectionLaw participationExtremeLimitLaw)))

theorem bulkPeriodicOrderedCountConditionedAnchorParticipationExtremeLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicOrderedCountConditionedAnchorParticipationExtremeLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left m B hB hBb C hPos
  intro _ _ s
  let : MetricSpace (ℝ × ExtremeCoordinateProcess) := metrizableSpaceMetric _
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L left s z hB C
    (fun n ↦ (continuous_sphericalParticipationExtreme (W n)).measurable) participationExtremeLimitLaw _ hPos
  exact tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    left hB hBb (fun n ↦ (continuous_sphericalParticipationExtreme (W n)).measurable)
    (tendsto_sphericalParticipationExtremePrefixLaw W hGrow)

end NHBandPoisson
