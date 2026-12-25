module

public import NHBandPoisson.PeriodicOrderedFullParticipationLaw
public import NHBandPoisson.PeriodicOrderedMarkConditioning

/-! The actual site-to-block participation fluctuation supplies a
Gaussian mark for each atom of the limiting periodic Poisson process. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicFullParticipationPointProcess (left : Bool) (s : ℝ) (z : ℂ) :
    FullAnchorInput (W + 1) L → AnchorDirectionPointProcess ℝ :=
  finitePeriodicOrderedMarkPointProcess left s z
    (fun p ↦ (periodicOrderedFullParticipationObservation (fun _ ↦ left) s z p).2)

theorem measurable_periodicFullParticipationPointProcess (left : Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicFullParticipationPointProcess (W := W) (L := L) left s z) :=
  measurable_finitePeriodicOrderedMarkPointProcess left s z
    (measurable_snd.comp (measurable_periodicOrderedFullParticipationObservation (fun _ ↦ left) s z))

def BulkPeriodicFullParticipationPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
          (measurable_periodicFullParticipationPointProcess left (s n) (z n))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw participationGaussianLaw : Measure (ℕ → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicFullParticipationPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullParticipationLaw) : BulkPeriodicFullParticipationPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullParticipationObservation (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullParticipationObservation (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicOrderedMarkPointProcessLaw (fun n ↦ W n + 1) L hN left s z hT
    participationGaussianLaw (hOrdered δ hδ hδ' W L hL hW hN hScale z hz (fun _ ↦ left))

def BulkPeriodicCountConditionedFullParticipationPointProcessLaw : Prop :=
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
          (measurable_periodicFullParticipationPointProcess left (s n) (z n))
          (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw participationGaussianLaw : Measure (ℕ → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedFullParticipationPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullParticipationLaw)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicCountConditionedFullParticipationPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left m B hB hBb C hPos _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullParticipationObservation (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullParticipationObservation (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicCountConditionedOrderedMarkPointProcessLaw hMean hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hScale z hz left hB hBb C hPos hT
    participationGaussianLaw (hOrdered δ hδ hδ' W L hL hW hN hScale z hz (fun _ ↦ left))

end NHBandPoisson
