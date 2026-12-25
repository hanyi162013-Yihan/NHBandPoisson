module

public import NHBandPoisson.ParticipationMaximumJointLaw
public import NHBandPoisson.PeriodicAnchorMaximumPointProcess

/-! Joint participation and maximum marks of sampled anchors have independent
Gaussian and Gumbel components in the growing-width Poisson regime. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_sphericalParticipationMaximumDirectionPrefixLaw (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦
        (measurable_sphericalParticipationMaximum (W n)).comp (measurable_pi_apply i))) atTop
      (𝓝 (iidAnchorDirectionPrefixLaw m participationMaximumLimitLaw)) :=
  tendsto_projectedSphericalDirectionPrefixLaw W
    (fun n ↦ (measurable_sphericalParticipationMaximum (W n)))
    (tendsto_sphericalParticipationMaximumLaw.comp hW) m

def BulkPeriodicAnchorParticipationMaximumPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
          ((measurable_sphericalParticipationMaximum (W n))))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw participationMaximumLimitLaw : Measure (ℕ → ℝ × ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicAnchorParticipationMaximumPointProcessLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicAnchorParticipationMaximumPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left _ _ s
  apply tendsto_periodicAnchorDirectionPointProcessLaw W L hN left s z
    (fun n ↦ (measurable_sphericalParticipationMaximum (W n))) participationMaximumLimitLaw
  exact tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) (fun n ↦ (measurable_sphericalParticipationMaximum (W n)))
    (tendsto_sphericalParticipationMaximumDirectionPrefixLaw W hGrow)

def BulkPeriodicCountConditionedAnchorParticipationMaximumPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
          (measurable_periodicAnchorDirectionPointProcess (L := L n) left (s n) (z n)
            ((measurable_sphericalParticipationMaximum (W n)))) (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw participationMaximumLimitLaw : Measure (ℕ → ℝ × ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedAnchorParticipationMaximumPointProcessLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicCountConditionedAnchorParticipationMaximumPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left m B hB hBb C hPos _ _ s
  apply tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw W L hN left s z hB C
    (fun n ↦ (measurable_sphericalParticipationMaximum (W n))) participationMaximumLimitLaw hPos
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L (fun _ ↦ left) s z hB C
    (fun n ↦ (measurable_sphericalParticipationMaximum (W n))) participationMaximumLimitLaw _ hPos
  exact tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) hB hBb (fun n ↦ (measurable_sphericalParticipationMaximum (W n)))
    (tendsto_sphericalParticipationMaximumDirectionPrefixLaw W hGrow)

end NHBandPoisson
