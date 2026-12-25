module

public import NHBandPoisson.PeriodicOrderedFullEntropyLaw
public import NHBandPoisson.PeriodicOrderedMarkConditioning

/-! A centered entropy fluctuation supplies a Gaussian mark for
each atom of the limiting periodic Poisson process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicFullEntropyPointProcess (left : Bool) (s : ℝ) (z : ℂ) :
    FullAnchorInput (W + 1) L → AnchorDirectionPointProcess ℝ :=
  finitePeriodicOrderedMarkPointProcess left s z
    (fun p ↦ (periodicOrderedFullEntropyObservation (fun _ ↦ left) s z p).2)

theorem measurable_periodicFullEntropyPointProcess (left : Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicFullEntropyPointProcess (W := W) (L := L) left s z) :=
  measurable_finitePeriodicOrderedMarkPointProcess left s z
    (measurable_snd.comp (measurable_periodicOrderedFullEntropyObservation (fun _ ↦ left) s z))

def BulkPeriodicFullEntropyPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
          (measurable_periodicFullEntropyPointProcess left (s n) (z n))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw sphericalEntropyGaussianLaw : Measure (ℕ → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicFullEntropyPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullEntropyLaw) : BulkPeriodicFullEntropyPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullEntropyObservation (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullEntropyObservation (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicOrderedMarkPointProcessLaw (fun n ↦ W n + 1) L hN left s z hT
    sphericalEntropyGaussianLaw (hOrdered δ hδ hδ' W L hL hW hN hScale z hz (fun _ ↦ left))

def BulkPeriodicCountConditionedFullEntropyPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (_ : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
        Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
          (measurable_periodicFullEntropyPointProcess left (s n) (z n))
          (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw sphericalEntropyGaussianLaw : Measure (ℕ → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedFullEntropyPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullEntropyLaw)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicCountConditionedFullEntropyPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left m B hB hBb C hPos _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullEntropyObservation (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullEntropyObservation (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicCountConditionedOrderedMarkPointProcessLaw hMean hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hScale z hz left hB hBb C hPos hT
    sphericalEntropyGaussianLaw (hOrdered δ hδ hδ' W L hL hW hN hScale z hz (fun _ ↦ left))

end NHBandPoisson
