module

public import NHBandPoisson.SphericalPowerMomentFluctuations
public import NHBandPoisson.PeriodicAnchorMaximumPointProcess

/-! The joint normalized power moments of a sampled spherical block give
a Gaussian vector mark in the growing-width Poisson regime. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem tendsto_sphericalPowerMomentDirectionPrefixLaw (p : I → ℕ) (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦
        (continuous_sphericalPowerMomentFluctuation p (W n)).measurable.comp (measurable_pi_apply i))) atTop
      (𝓝 (iidAnchorDirectionPrefixLaw m (sphericalPowerGaussianLaw p))) :=
  tendsto_projectedSphericalDirectionPrefixLaw W
    (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable)
    ((tendsto_sphericalPowerMomentFluctuationLaw p).comp hW) m

def BulkPeriodicAnchorPowerMomentPointProcessLaw (p : I → ℕ) : Prop :=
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
          ((continuous_sphericalPowerMomentFluctuation p (W n)).measurable))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw (sphericalPowerGaussianLaw p) : Measure (ℕ → EuclideanSpace ℝ I)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicAnchorPowerMomentPointProcessLaw_of_jointLaw (p : I → ℕ)
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicAnchorPowerMomentPointProcessLaw p := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left _ _ s
  apply tendsto_periodicAnchorDirectionPointProcessLaw W L hN left s z
    (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable) (sphericalPowerGaussianLaw p)
  exact tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable)
    (tendsto_sphericalPowerMomentDirectionPrefixLaw p W hGrow)

def BulkPeriodicCountConditionedAnchorPowerMomentPointProcessLaw (p : I → ℕ) : Prop :=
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
            ((continuous_sphericalPowerMomentFluctuation p (W n)).measurable)) (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw (sphericalPowerGaussianLaw p) : Measure (ℕ → EuclideanSpace ℝ I)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedAnchorPowerMomentPointProcessLaw_of_profileCountLaw (p : I → ℕ)
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicCountConditionedAnchorPowerMomentPointProcessLaw p := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left m B hB hBb C hPos _ _ s
  apply tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw W L hN left s z hB C
    (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable) (sphericalPowerGaussianLaw p) hPos
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L (fun _ ↦ left) s z hB C
    (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable) (sphericalPowerGaussianLaw p) _ hPos
  exact tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) hB hBb (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (W n)).measurable)
    (tendsto_sphericalPowerMomentDirectionPrefixLaw p W hGrow)

end NHBandPoisson
