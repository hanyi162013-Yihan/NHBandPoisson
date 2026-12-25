module

public import NHBandPoisson.IndependentEmpiricalEmbedding
public import NHBandPoisson.PeriodicSampledAnchorCountConditioning

/-! Independently sampled matrices and their anchor assignments have
an almost-sure empirical limit, with or without count conditioning. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkIndependentSampledAnchorProfileEmpirical : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∀ᵐ p ∂Measure.infinitePi (fun n ↦ fullOrientedLineAnchorLaw (W n) (L n)),
        Tendsto (fun n ↦ empiricalObservationLaw
          (fun k ↦ periodicSampledAnchorProfileJointObservation (s k) (z k) (p k)) n)
          atTop (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation))

theorem bulkIndependentSampledAnchorProfileEmpirical_of_jointLaw
    (hLaw : BulkPeriodicSampledAnchorProfileJointLaw) : BulkIndependentSampledAnchorProfileEmpirical := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  exact ae_tendsto_empirical_of_infinitePi (fun n ↦ fullOrientedLineAnchorLaw (W n) (L n))
    (fun n ↦ periodicSampledAnchorProfileJointObservation (s n) (z n))
    (fun n ↦ measurable_periodicSampledAnchorProfileJointObservation (s n) (z n))
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz)

def BulkIndependentSampledAnchorProfileConditionedEmpirical : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
          let D := poissonSpectralCountVectorEvent B C
          ∀ᵐ p ∂Measure.infinitePi (fun n ↦ conditionalInputLaw (fullOrientedLineAnchorLaw (W n) (L n)) (E n)),
            Tendsto (fun n ↦ empiricalObservationLaw
              (fun k ↦ periodicSampledAnchorProfileCountObservation (s k) (z k) B (p k)) n) atTop
              (𝓝 (conditionedObservationLaw MarkedPoissonSample.law
                (measurable_poissonSampledAnchorProfileCountObservation hB) D)) ∧
              ∀ᶠ n in atTop, p n ∈ E n

theorem bulkIndependentSampledAnchorProfileConditionedEmpirical_of_conditionedLaw
    (hLaw : BulkPeriodicSampledAnchorProfileCountConditionedLaw) :
    BulkIndependentSampledAnchorProfileConditionedEmpirical := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let Q n := conditionalInputLaw (μ n) (E n)
  let F n := periodicSampledAnchorProfileCountObservation (W := W n) (L := L n) (s n) (z n) B
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB
  obtain ⟨hPositive, hWeak⟩ := hLaw δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  have hRun := ae_tendsto_empirical_of_infinitePi Q F hF (by
    simp_rw [Q, observationLaw_conditionalInputLaw_eq]
    exact hWeak)
  have hAE n : ∀ᵐ p ∂Measure.infinitePi Q, 0 < (μ n).real (E n) → p n ∈ E n := by
    have hEval : (Measure.infinitePi Q).map (fun p ↦ p n) = Q n := Measure.infinitePi_map_eval Q n
    have hAt : ∀ᵐ a ∂Q n, 0 < (μ n).real (E n) → a ∈ E n := by
      by_cases hp : 0 < (μ n).real (E n)
      · have hn : μ n (E n) ≠ 0 := fun h ↦ hp.ne' (by rw [measureReal_def, h, ENNReal.toReal_zero])
        exact (ae_mem_conditionalInputLaw_of_nonzero _
          (measurableSet_sampledAnchorProfileCountVectorEvent (s n) (z n) hB C) hn).mono
          fun _ h _ ↦ h
      · exact ae_of_all _ (fun _ h ↦ (hp h).elim)
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable (hEval.symm ▸ hAt)
  filter_upwards [hRun, ae_all_iff.mpr hAE] with p hp hE
  exact ⟨hp, hPositive.mono fun n hn ↦ hE n hn⟩

end NHBandPoisson
