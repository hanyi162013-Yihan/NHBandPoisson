module

public import NHBandPoisson.CrossoverFiniteReturnWeightedLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! An independent mark remains independent after applying a return
weight to the path factor and normalizing the weighted law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem crossover_map_withDensity_readout {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) {f : Y → Z} (hf : Measurable f) {d : Z → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  exact (setLIntegral_map (μ := μ) hs hd hf).symm

def crossoverMarkedReturnProduct {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (G : ProbabilityMeasure M) (Q : ProbabilityMeasure (X × ℝ)) :
    ProbabilityMeasure ((M × X) × ℝ) :=
  (G.prod Q).map (MeasurableEquiv.prodAssoc : (M × X) × ℝ ≃ᵐ M × (X × ℝ)).symm

theorem toMeasure_crossoverFiniteReturnWeightedProjection_markedProduct
    {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (G : ProbabilityMeasure M) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Integrable (Prod.snd : X × ℝ → ℝ) (Q : Measure (X × ℝ)))
    (hI : Integrable (Prod.snd : (M × X) × ℝ → ℝ) (crossoverMarkedReturnProduct G Q : Measure ((M × X) × ℝ))) :
    (crossoverFiniteReturnWeightedProjection (crossoverMarkedReturnProduct G Q) hI : Measure (M × X)) =
      (G : Measure M).prod (crossoverFiniteReturnWeightedProjection Q hQ : Measure X) := by
  let a := (MeasurableEquiv.prodAssoc : (M × X) × ℝ ≃ᵐ M × (X × ℝ)).symm
  let D (p : X × ℝ) := ENNReal.ofReal p.2
  let d (p : (M × X) × ℝ) := ENNReal.ofReal p.2
  have hD : Measurable D := measurable_snd.ennreal_ofReal
  have hd : Measurable d := measurable_snd.ennreal_ofReal
  let μ := (G : Measure M)
  let ν := (Q : Measure (X × ℝ))
  let _ : IsFiniteMeasure (ν.withDensity D) := isFiniteMeasure_withDensity_ofReal hQ.2
  have hA : (crossoverMarkedReturnProduct G Q : Measure ((M × X) × ℝ)) = (μ.prod ν).map a := by
    unfold crossoverMarkedReturnProduct
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  unfold crossoverFiniteReturnWeightedProjection
  change (((crossoverMarkedReturnProduct G Q : Measure ((M × X) × ℝ))).withDensity d).map Prod.fst =
    μ.prod ((ν.withDensity D).map Prod.fst)
  rw [hA, ← crossover_map_withDensity_readout (μ.prod ν) a.measurable hd]
  change (((μ.prod ν).withDensity (fun p ↦ D p.2)).map a).map Prod.fst = _
  rw [← prod_withDensity_right hD, Measure.map_map measurable_fst a.measurable]
  change (μ.prod (ν.withDensity D)).map (Prod.map id Prod.fst) = _
  rw [← Measure.map_prod_map μ (ν.withDensity D) measurable_id measurable_fst, Measure.map_id]

set_option maxHeartbeats 6600000 in
theorem normalize_crossoverFiniteReturnWeightedProjection_markedProduct
    {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [Nonempty M] [Nonempty X]
    (G : ProbabilityMeasure M) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Integrable (Prod.snd : X × ℝ → ℝ) (Q : Measure (X × ℝ)))
    (hQ₀ : ∀ᵐ p : X × ℝ ∂(Q : Measure (X × ℝ)), 0 < p.2)
    (hI : Integrable (Prod.snd : (M × X) × ℝ → ℝ) (crossoverMarkedReturnProduct G Q : Measure ((M × X) × ℝ))) :
    (crossoverFiniteReturnWeightedProjection (crossoverMarkedReturnProduct G Q) hI).normalize =
      G.prod (crossoverFiniteReturnWeightedProjection Q hQ).normalize := by
  let A := crossoverFiniteReturnWeightedProjection (crossoverMarkedReturnProduct G Q) hI
  let B := crossoverFiniteReturnWeightedProjection Q hQ
  have he : (A : Measure (M × X)) = (G : Measure M).prod (B : Measure X) :=
    toMeasure_crossoverFiniteReturnWeightedProjection_markedProduct G Q hQ hI
  have hB : B ≠ 0 := crossoverFiniteReturnWeightedProjection_ne_zero Q hQ hQ₀
  have hm : A.mass = B.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, he, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
  have hA : A ≠ 0 := (FiniteMeasure.mass_nonzero_iff _).mp (hm.symm ▸ (FiniteMeasure.mass_nonzero_iff _).mpr hB)
  change A.normalize = G.prod B.normalize
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_prod]
  apply Measure.ext_prod
  intro s t hs ht
  rw [A.toMeasure_normalize_eq_of_nonzero hA, B.toMeasure_normalize_eq_of_nonzero hB, hm, he,
    Measure.coe_nnreal_smul_apply, Measure.prod_prod, Measure.prod_prod, Measure.coe_nnreal_smul_apply]
  ac_rfl

theorem tendsto_normalize_crossoverFiniteReturnWeightedProjection_markedProduct
    {M X : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty M] [Nonempty X]
    (G : ProbabilityMeasure M) (Q : ProbabilityMeasure (X × ℝ))
    {P : ℕ → ProbabilityMeasure ((M × X) × ℝ)} (h : Tendsto P atTop (𝓝 (crossoverMarkedReturnProduct G Q)))
    {K : ℝ}
    (hK : ∀ᶠ n in atTop, Integrable (fun x : (M × X) × ℝ ↦ x.2^2) (P n : Measure ((M × X) × ℝ)) ∧
      (∫ x : (M × X) × ℝ, x.2^2 ∂(P n : Measure ((M × X) × ℝ))) ≤ K)
    (hP : ∀ n, Integrable (Prod.snd : (M × X) × ℝ → ℝ) (P n : Measure ((M × X) × ℝ)))
    (hP₀ : ∀ n, ∀ᵐ x : (M × X) × ℝ ∂(P n : Measure ((M × X) × ℝ)), 0 ≤ x.2)
    (hQ : Integrable (Prod.snd : X × ℝ → ℝ) (Q : Measure (X × ℝ)))
    (hQ₀ : ∀ᵐ p : X × ℝ ∂(Q : Measure (X × ℝ)), 0 < p.2) :
    Tendsto (fun n ↦ (crossoverFiniteReturnWeightedProjection (P n) (hP n)).normalize) atTop
      (𝓝 (G.prod (crossoverFiniteReturnWeightedProjection Q hQ).normalize)) := by
  let A := crossoverMarkedReturnProduct G Q
  let a := (MeasurableEquiv.prodAssoc : (M × X) × ℝ ≃ᵐ M × (X × ℝ)).symm
  have hA₀ : ∀ᵐ x : (M × X) × ℝ ∂(A : Measure ((M × X) × ℝ)), 0 < x.2 := by
    change ∀ᵐ x : (M × X) × ℝ ∂(((G.prod Q).map a : ProbabilityMeasure ((M × X) × ℝ)) : Measure ((M × X) × ℝ)), 0 < x.2
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    apply (ae_map_iff a.measurable.aemeasurable (measurableSet_lt measurable_const measurable_snd)).2
    exact (measurePreserving_snd (μ := (G : Measure M)) (ν := (Q : Measure (X × ℝ)))).quasiMeasurePreserving.ae hQ₀
  obtain ⟨hI, hLim⟩ := tendsto_crossoverFiniteReturnWeightedProjection h hK hP hP₀
    (hA₀.mono fun _ hp ↦ hp.le)
  have hA := crossoverFiniteReturnWeightedProjection_ne_zero A hI hA₀
  have hN := FiniteMeasure.tendsto_normalize_of_tendsto hLim hA
  rwa [normalize_crossoverFiniteReturnWeightedProjection_markedProduct G Q hQ hQ₀ hI] at hN

end NHBandPoisson
