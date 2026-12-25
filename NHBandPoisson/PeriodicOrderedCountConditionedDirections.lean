module

public import NHBandPoisson.PeriodicOrderedAnchorCountDirectionLaw
public import NHBandPoisson.WeakConditioningContinuousIndicator
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! Conditioning on a positive-probability Borel spectral count event
preserves the independent whole direction array in the limiting law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_conditionedIdentityLaw_of_isClopen {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) (h : Tendsto P atTop (𝓝 Q))
    {E : Set X} (hE : IsClopen E) (hPos : 0 < (Q : Measure X).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure X) measurable_id E) atTop
      (𝓝 (conditionedObservationLaw (Q : Measure X) measurable_id E)) := by
  let w : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (E.indicator (1 : X → ℝ)) (hE.continuous_indicator continuous_one) 1 (fun x ↦ by
      by_cases hx : x ∈ E <;> simp [hx])
  exact tendsto_conditionedIdentityLaw_of_common_continuous_indicator P Q h hE.1.measurableSet w
    (fun _ ↦ ae_of_all _ (fun _ ↦ rfl)) (ae_of_all _ (fun _ ↦ rfl)) hPos

variable {m : ℕ} {Y : Type*} [MeasurableSpace Y]

def periodicProjectedOrderedCountConditionedDirectionLaw {W L : ℕ}
    [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (C : Set (Fin m → ℕ)) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (SampledAnchorProfileCountObservation m × (ℕ → Y)) :=
  conditionedObservationLaw (fullOrientedLineAnchorLaw W L)
    (measurable_periodicOrderedAnchorCountDirectionObservation left s z hB hD)
    (sampledAnchorProfileCountVectorEvent s z B C)

set_option maxHeartbeats 1200000 in
theorem tendsto_periodicProjectedOrderedCountConditionedDirectionLaw
    [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (left : ℕ → Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin m → ℕ))
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) (Q : ProbabilityMeasure Y)
    (h : Tendsto (fun n ↦ periodicProjectedOrderedAnchorCountDirectionLaw (L := L n) left (s n) (z n) hB (hD n))
      atTop (𝓝 ((observationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)).prod
        (iidOrderedAnchorDirectionLaw Q))))
    (hPos : 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C)) :
    Tendsto (fun n ↦ periodicProjectedOrderedCountConditionedDirectionLaw (L := L n) left (s n) (z n) hB C (hD n))
      atTop (𝓝 ((conditionedObservationLaw MarkedPoissonSample.law
        (measurable_poissonSampledAnchorProfileCountObservation hB) (poissonSpectralCountVectorEvent B C)).prod
        (iidOrderedAnchorDirectionLaw Q))) := by
  let E₀ : Set (SampledAnchorProfileCountObservation m) := Prod.snd ⁻¹' C
  let E : Set (SampledAnchorProfileCountObservation m × (ℕ → Y)) := Prod.fst ⁻¹' E₀
  have hE₀ : IsClopen E₀ := (isClopen_discrete C).preimage continuous_snd
  have hE : IsClopen E := hE₀.preimage continuous_fst
  let P n := periodicProjectedOrderedAnchorCountDirectionLaw (L := L n) left (s n) (z n) hB (hD n)
  let H := observationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)
  let K := iidOrderedAnchorDirectionLaw Q
  let G := poissonSampledAnchorProfileCountObservation B
  have hG : Measurable G := measurable_poissonSampledAnchorProfileCountObservation hB
  have hGH : MeasurePreserving G MarkedPoissonSample.law (H : Measure (SampledAnchorProfileCountObservation m)) := ⟨hG, rfl⟩
  have hPoissonMass : (H : Measure (SampledAnchorProfileCountObservation m)).real E₀ =
      MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) := by
    change (MarkedPoissonSample.law.map G).real E₀ = _
    rw [map_measureReal_apply hG hE₀.1.measurableSet]
    rfl
  have hHK : MeasurePreserving Prod.fst
      ((H : Measure (SampledAnchorProfileCountObservation m)).prod (K : Measure (ℕ → Y)))
      (H : Measure (SampledAnchorProfileCountObservation m)) := measurePreserving_fst
  have hMass : (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))).real E = (H : Measure (SampledAnchorProfileCountObservation m)).real E₀ := by
    change (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))).real (Prod.fst ⁻¹' E₀) = _
    rw [← map_measureReal_apply measurable_fst hE₀.1.measurableSet, ProbabilityMeasure.toMeasure_prod, hHK.map_eq]
  have hPosH : 0 < (H : Measure (SampledAnchorProfileCountObservation m)).real E₀ := hPoissonMass.symm ▸ hPos
  have hPosHK : 0 < (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))).real E := hMass.symm ▸ hPosH
  have hCond := tendsto_conditionedIdentityLaw_of_isClopen P (H.prod K) h hE hPosHK
  have hP n : conditionedObservationLaw (↑(P n) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) measurable_id E =
      periodicProjectedOrderedCountConditionedDirectionLaw (L := L n) left (s n) (z n) hB C (hD n) := by
    let F := periodicOrderedAnchorCountDirectionObservation (W := W n) (L := L n) left (s n) (z n) B (D n)
    have hF : Measurable F := measurable_periodicOrderedAnchorCountDirectionObservation _ _ _ hB (hD n)
    have hM : MeasurePreserving F (fullOrientedLineAnchorLaw (W n) (L n)) (↑(P n) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) := ⟨hF, rfl⟩
    exact (conditionedObservationLaw_comp_of_measurePreserving hM measurable_id hE.1.measurableSet).symm
  have hLimit : conditionedObservationLaw (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) measurable_id E =
      (conditionedObservationLaw MarkedPoissonSample.law hG (poissonSpectralCountVectorEvent B C)).prod K := by
    have hNZH : (H : Measure (SampledAnchorProfileCountObservation m)) E₀ ≠ 0 := fun he ↦ hPosH.ne' (by simp [measureReal_def, he])
    have hNZHK : (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) E ≠ 0 := by
      intro he
      exact hPosHK.ne' ((congrArg ENNReal.toReal he).trans ENNReal.toReal_zero)
    have hBase := conditionedObservationLaw_comp_of_measurePreserving hGH measurable_id hE₀.1.measurableSet
    apply ProbabilityMeasure.toMeasure_injective
    change (↑(conditionedObservationLaw
      (↑(H.prod K) : Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) measurable_id E) :
        Measure (SampledAnchorProfileCountObservation m × (ℕ → Y))) =
      (↑(conditionedObservationLaw MarkedPoissonSample.law (measurable_id.comp hG) (G ⁻¹' E₀)) :
        Measure (SampledAnchorProfileCountObservation m)).prod
        (K : Measure (ℕ → Y))
    rw [hBase, conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZHK,
      conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZH, Measure.map_id, Measure.map_id]
    exact cond_prod_preimage_fst (H : Measure (SampledAnchorProfileCountObservation m)) (K : Measure (ℕ → Y)) E₀
  simpa only [hP, hLimit] using hCond

end NHBandPoisson
