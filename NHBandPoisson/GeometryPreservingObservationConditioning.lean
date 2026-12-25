module

public import NHBandPoisson.ProportionalPoissonConditionedPositions
public import NHBandPoisson.PeriodicOrderedCountConditionedDirections

/-! Observation of independent marks preserves the geometry marginal
and commutes with conditioning on events of that geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {X Y R S : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace S]
variable (κ : Measure S) [IsProbabilityMeasure κ]
variable {F : (X × R) × S → X × Y} (hF : Measurable F)
variable (hFirst : Prod.fst ∘ F = Prod.fst ∘ Prod.fst)

include hFirst

theorem observationLaw_prod_map_fst_of_geometry
    (Q : ProbabilityMeasure (X × R)) :
    (observationLaw ((Q : Measure (X × R)).prod κ) hF).map Prod.fst = Q.map Prod.fst := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((Q : Measure (X × R)).prod κ).map F).map Prod.fst = (Q : Measure (X × R)).map Prod.fst
  rw [Measure.map_map measurable_fst hF, hFirst, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp

theorem conditionedObservationLaw_prod_of_geometry
    (Q : ProbabilityMeasure (X × R)) {E : Set X} (hE : MeasurableSet E)
    (hPos : (Q : Measure (X × R)) (Prod.fst ⁻¹' E) ≠ 0) :
    conditionedObservationLaw (observationLaw ((Q : Measure (X × R)).prod κ) hF : Measure (X × Y))
        measurable_id (Prod.fst ⁻¹' E) =
      observationLaw ((conditionedObservationLaw (Q : Measure (X × R)) measurable_id (Prod.fst ⁻¹' E) :
        Measure (X × R)).prod κ) hF := by
  let μ : Measure (X × R) := Q
  let D : Set (X × R) := Prod.fst ⁻¹' E
  let D' : Set (X × Y) := Prod.fst ⁻¹' E
  have hD' : MeasurableSet D' := measurable_fst hE
  have hPreimage : F ⁻¹' D' = Prod.fst ⁻¹' D := by
    change (Prod.fst ∘ F) ⁻¹' E = (Prod.fst ∘ Prod.fst) ⁻¹' E
    rw [hFirst]
  have hMP : MeasurePreserving F (μ.prod κ) (observationLaw ((Q : Measure (X × R)).prod κ) hF : Measure (X × Y)) :=
    ⟨hF, rfl⟩
  have hSrc : (μ.prod κ) (F ⁻¹' D') ≠ 0 := by
    rw [hPreimage, ← Measure.map_apply measurable_fst (show MeasurableSet D from measurable_fst hE),
      Measure.map_fst_prod]
    simpa using hPos
  rw [← conditionedObservationLaw_comp_of_measurePreserving hMP measurable_id hD']
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hSrc]
  change (cond (μ.prod κ) (F ⁻¹' D')).map F =
    ((conditionedObservationLaw μ measurable_id D : Measure (X × R)).prod κ).map F
  rw [hPreimage, cond_prod_preimage_fst, conditionedObservationLaw_toMeasure_of_ne_zero _ _ hPos, Measure.map_id]

set_option maxHeartbeats 2200000 in
theorem tendsto_conditionedObservationLaw_of_geometry
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} {p : ∀ n, Ω n → Y}
    (hg : ∀ n, Measurable (g n)) (hp : ∀ n, Measurable (p n))
    {Q : ProbabilityMeasure (X × R)}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (hp n))) atTop
      (𝓝 (observationLaw ((Q : Measure (X × R)).prod κ) hF)))
    {E : Set X} (hE : IsClopen E) (hPos : 0 < (Q : Measure (X × R)).real (Prod.fst ⁻¹' E)) :
    Tendsto (fun n ↦ conditionedObservationLaw (μ n) ((hg n).prodMk (hp n)) (g n ⁻¹' E)) atTop
      (𝓝 (observationLaw ((conditionedObservationLaw (Q : Measure (X × R)) measurable_id (Prod.fst ⁻¹' E) :
        Measure (X × R)).prod κ) hF)) := by
  let D : Set (X × Y) := Prod.fst ⁻¹' E
  let P := observationLaw ((Q : Measure (X × R)).prod κ) hF
  let Pn n := observationLaw (μ n) ((hg n).prodMk (hp n))
  have hD : IsClopen D := hE.preimage continuous_fst
  have hMass : (P : Measure (X × Y)).real D = (Q : Measure (X × R)).real (Prod.fst ⁻¹' E) := by
    rw [← map_measureReal_apply (μ := (P : Measure (X × Y))) measurable_fst hE.1.measurableSet,
      ← map_measureReal_apply (μ := (Q : Measure (X × R))) measurable_fst hE.1.measurableSet]
    exact congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X).real E)
      (observationLaw_prod_map_fst_of_geometry κ hF hFirst Q)
  have h := tendsto_conditionedIdentityLaw_of_isClopen Pn P hWeak hD (hMass.symm ▸ hPos)
  have hPos' : (Q : Measure (X × R)) (Prod.fst ⁻¹' E) ≠ 0 :=
    fun h0 ↦ by simp only [Measure.real, h0, ENNReal.toReal_zero, lt_irrefl] at hPos
  change Tendsto _ atTop (𝓝 (conditionedObservationLaw
    (observationLaw ((Q : Measure (X × R)).prod κ) hF : Measure (X × Y)) measurable_id (Prod.fst ⁻¹' E))) at h
  rw [conditionedObservationLaw_prod_of_geometry κ hF hFirst Q hE.1.measurableSet hPos'] at h
  refine h.congr fun n ↦ ?_
  have hMP : MeasurePreserving (fun x ↦ (g n x, p n x)) (μ n) (Pn n : Measure (X × Y)) :=
    ⟨(hg n).prodMk (hp n), rfl⟩
  exact (conditionedObservationLaw_comp_of_measurePreserving hMP measurable_id hD.1.measurableSet).symm

end NHBandPoisson
