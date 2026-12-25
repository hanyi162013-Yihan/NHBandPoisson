module

public import NHBandPoisson.SphericalMaximumGumbel
public import NHBandPoisson.PeriodicCountConditionedAnchorDirectionProcess
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! The centered largest share at the sampled anchor has an independent
Gumbel mark at each microscopic Poisson point as the width grows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_projectedSphericalDirectionPrefixLaw {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (W : ℕ → ℕ) {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n))
    {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ observationLaw (sphericalCoordinateShareLaw (W n)) (hD n)) atTop (𝓝 Q))
    (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦ (hD n).comp (measurable_pi_apply i))) atTop
      (𝓝 (iidAnchorDirectionPrefixLaw m Q)) := by
  let K n := observationLaw (sphericalCoordinateShareLaw (W n)) (hD n)
  have hT : Tendsto (fun n ↦ (fun _ : Fin m ↦ K n)) atTop (𝓝 (fun _ : Fin m ↦ Q)) :=
    tendsto_pi_nhds.mpr (fun _ ↦ hQ)
  have hPi := (ProbabilityMeasure.continuous_pi (ι := Fin m) (α := fun _ ↦ Y)).continuousAt.tendsto.comp hT
  have hMap n : ProbabilityMeasure.pi (fun _ : Fin m ↦ K n) =
      observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
        (Measurable.of_eval fun i : Fin m ↦ (hD n).comp (measurable_pi_apply i)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.pi (fun _ : Fin m ↦ (sphericalCoordinateShareLaw (W n)).map (D n)) =
      (Measure.pi fun _ : Fin m ↦ sphericalCoordinateShareLaw (W n)).map (fun x i ↦ D n (x i))
    exact (Measure.pi_map_pi (fun _ ↦ (hD n).aemeasurable)).symm
  have hTarget : ProbabilityMeasure.pi (fun _ : Fin m ↦ Q) = iidAnchorDirectionPrefixLaw m Q := rfl
  change Tendsto (fun n ↦ ProbabilityMeasure.pi (fun _ : Fin m ↦ K n)) atTop
    (𝓝 (ProbabilityMeasure.pi (fun _ : Fin m ↦ Q))) at hPi
  simpa only [hMap, hTarget] using hPi

theorem tendsto_sphericalMaximumDirectionPrefixLaw (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) m)
      (Measurable.of_eval fun i : Fin m ↦ (measurable_centeredSphericalMaximum (W n)).comp (measurable_pi_apply i)))
      atTop (𝓝 (iidAnchorDirectionPrefixLaw m standardGumbelLaw)) :=
  tendsto_projectedSphericalDirectionPrefixLaw W (fun n ↦ measurable_centeredSphericalMaximum (W n))
    (tendsto_centeredSphericalMaximumLaw.comp hW) m

def BulkPeriodicAnchorMaximumPointProcessLaw : Prop :=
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
          (measurable_centeredSphericalMaximum (W n)))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw standardGumbelLaw : Measure (ℕ → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicAnchorMaximumPointProcessLaw_of_jointLaw
    (hFull : BulkPeriodicSampledAnchorProfileJointLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicAnchorMaximumPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left
  intro _ _ s
  apply tendsto_periodicAnchorDirectionPointProcessLaw W L hN left s z
    (fun n ↦ measurable_centeredSphericalMaximum (W n)) standardGumbelLaw
  exact tendsto_periodicProjectedOrderedAnchorDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) (fun n ↦ measurable_centeredSphericalMaximum (W n))
    (tendsto_sphericalMaximumDirectionPrefixLaw W hGrow)

def BulkPeriodicCountConditionedAnchorMaximumPointProcessLaw : Prop :=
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
            (measurable_centeredSphericalMaximum (W n))) (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw standardGumbelLaw : Measure (ℕ → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedAnchorMaximumPointProcessLaw_of_profileCountLaw
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicCountConditionedAnchorMaximumPointProcessLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz left m B hB hBb C hPos
  intro _ _ s
  apply tendsto_periodicCountConditionedAnchorDirectionPointProcessLaw W L hN left s z hB C
    (fun n ↦ measurable_centeredSphericalMaximum (W n)) standardGumbelLaw hPos
  apply tendsto_periodicProjectedOrderedCountConditionedDirectionLaw W L (fun _ ↦ left) s z hB C
    (fun n ↦ measurable_centeredSphericalMaximum (W n)) standardGumbelLaw _ hPos
  exact tendsto_periodicProjectedOrderedAnchorCountDirectionLaw hFull hWeak hδ hδ' W L hW hL hN hScale z hz
    (fun _ ↦ left) hB hBb (fun n ↦ measurable_centeredSphericalMaximum (W n))
    (tendsto_sphericalMaximumDirectionPrefixLaw W hGrow)

end NHBandPoisson
