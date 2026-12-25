module

public import NHBandPoisson.PeriodicOrderedFullPowerMomentLaw
public import NHBandPoisson.PeriodicOrderedMarkConditioning

/-! For a prescribed positive power order, the whole-eigenvector
site fluctuation supplies a Gaussian mark for every limiting Poisson atom. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicFullPowerMomentPointProcess (j : ℕ) (left : Bool) (s : ℝ) (z : ℂ) :
    FullAnchorInput (W + 1) L → AnchorDirectionPointProcess ℝ :=
  finitePeriodicOrderedMarkPointProcess left s z
    (fun p ↦ (periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) s z p).2)

theorem measurable_periodicFullPowerMomentPointProcess (j : ℕ) (left : Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicFullPowerMomentPointProcess (W := W) (L := L) j left s z) :=
  measurable_finitePeriodicOrderedMarkPointProcess left s z
    (measurable_snd.comp (measurable_periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) s z))

def BulkPeriodicFullPowerMomentPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ j : ℕ, j ≠ 0 → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
          (measurable_periodicFullPowerMomentPointProcess j left (s n) (z n))) atTop
        (𝓝 (observationLaw (MarkedPoissonSample.law.prod
          (iidOrderedAnchorDirectionLaw (sitePowerMomentGaussianLaw j) : Measure (ℕ → ℝ)))
          (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicFullPowerMomentPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullPowerMomentLaw) : BulkPeriodicFullPowerMomentPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz j hj left _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicOrderedMarkPointProcessLaw (fun n ↦ W n + 1) L hN left s z hT
    (sitePowerMomentGaussianLaw j) (hOrdered δ hδ hδ' W L hL hW hN hScale z hz j hj (fun _ ↦ left))

def BulkPeriodicCountConditionedFullPowerMomentPointProcessLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ j : ℕ, j ≠ 0 → ∀ (left : Bool)
      (m : ℕ) (B : Fin m → Set ℂ) (_ : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
        Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
          (measurable_periodicFullPowerMomentPointProcess j left (s n) (z n))
          (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
          (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
              (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
            (iidOrderedAnchorDirectionLaw (sitePowerMomentGaussianLaw j) : Measure (ℕ → ℝ)))
            (measurable_poissonAnchorDirectionPointProcess left)))

theorem bulkPeriodicCountConditionedFullPowerMomentPointProcessLaw_of_orderedLaw
    (hOrdered : BulkPeriodicOrderedFullPowerMomentLaw)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicCountConditionedFullPowerMomentPointProcessLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz j hj left m B hB hBb C hPos _ _ s
  let T n (p : FullAnchorInput (W n + 1) (L n)) :=
    (periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) (s n) (z n) p).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedFullPowerMomentObservation j (fun _ ↦ left) (s n) (z n))
  exact tendsto_periodicCountConditionedOrderedMarkPointProcessLaw hMean hδ hδ'
    (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hScale z hz left hB hBb C hPos hT
    (sitePowerMomentGaussianLaw j) (hOrdered δ hδ hδ' W L hL hW hN hScale z hz j hj (fun _ ↦ left))

end NHBandPoisson
