module

public import NHBandPoisson.PoissonNearestPairBisector
public import NHBandPoisson.PoissonNearestConditionalGapWeakLimit
public import NHBandPoisson.ObservationVariationWeakLimit

/-! Given a change of nearest atom, the mutual bisector of the
two endpoint winners crosses the segment at an asymptotically uniform fraction. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def conditionalNearestPairBisectorProbability (r : ℝ) : ProbabilityMeasure ℝ :=
  (conditionalNearestPairGapProbability r).map (nearestPairGapBisectorFraction r)

theorem toMeasure_conditionalNearestPairBisectorProbability {r : ℝ} (hr : 0 < r) :
    (conditionalNearestPairBisectorProbability r : Measure ℝ) =
      (ProbabilityTheory.cond law (distinctNearestPairEvent 0 (r : ℂ))).map
        (pairBisectorFraction r ∘ nearestPairAt 0 (r : ℂ)) := by
  change Measure.map (nearestPairGapBisectorFraction r) (conditionalNearestPairGapProbability r : Measure _) = _
  rw [conditionalNearestPairGapProbability_toMeasure hr, conditionalNearestPairGapLaw,
    Measure.map_map (measurable_nearestPairGapBisectorFraction r)
      ((measurable_nearestPairGapCoordinates r).comp (measurable_nearestPairAt _ _))]
  congr 1
  funext p
  exact nearestPairGapBisectorFraction_coordinates hr _

private theorem tendsto_nearestPairGapLimitLaw_map_bisector {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ProbabilityMeasure.map
      (⟨nearestPairGapLimitLaw, inferInstance⟩ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)))
      (nearestPairGapBisectorFraction (r n))) atTop (𝓝 (⟨openUnitUniform, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hMap (n : ℕ) :
      (∫ t, f t ∂nearestPairGapLimitLaw.map (nearestPairGapBisectorFraction (r n))) =
        ∫ p, f (nearestPairGapBisectorFraction (r n) p) ∂nearestPairGapLimitLaw :=
    integral_map (measurable_nearestPairGapBisectorFraction (r n)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  have hTarget : (∫ t, f t ∂openUnitUniform) =
      ∫ p, f (nearestPairGapFraction p) ∂nearestPairGapLimitLaw := by
    rw [← map_nearestPairGapLimitLaw_fraction,
      integral_map measurable_nearestPairGapFraction.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change Tendsto (fun n ↦ ∫ t, f t ∂nearestPairGapLimitLaw.map (nearestPairGapBisectorFraction (r n)))
      atTop (𝓝 (∫ t, f t ∂openUnitUniform))
  simp only [hMap, hTarget]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
  · exact Eventually.of_forall fun n ↦
      (f.continuous.measurable.comp (measurable_nearestPairGapBisectorFraction (r n))).aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ ae_of_all _ fun p ↦ f.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards [ae_nearestPairGapLimitLaw_posRange] with p hp
    exact (f.continuous.tendsto _).comp ((tendsto_nearestPairGapBisectorFraction hp.1 hp.2.1 hp.2.2).comp hr)

theorem tendsto_conditionalNearestPairBisectorProbability :
    Tendsto conditionalNearestPairBisectorProbability (𝓝[>] (0 : ℝ))
      (𝓝 (⟨openUnitUniform, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  let Q : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)) := ⟨nearestPairGapLimitLaw, inferInstance⟩
  let Pₙ (n : ℕ) := conditionalNearestPairBisectorProbability (r n)
  let Qₙ (n : ℕ) := Q.map (nearestPairGapBisectorFraction (r n))
  have hQ : Tendsto Qₙ atTop (𝓝 (⟨openUnitUniform, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    tendsto_nearestPairGapLimitLaw_map_bisector (hr.mono_right nhdsWithin_le_nhds)
  change Tendsto Pₙ atTop _
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation Pₙ Qₙ _ hQ
  intro ε hε
  have hUniform := hr.eventually (Metric.tendstoUniformly_iff.mp
    tendstoUniformly_conditionalNearestPairGapLaw ε hε)
  have hPos := hr.eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Ioi 0)
  filter_upwards [hUniform, hPos] with n hn hnr B hB
  let F := nearestPairGapBisectorFraction (r n)
  have hF : Measurable F := measurable_nearestPairGapBisectorFraction _
  change |((conditionalNearestPairGapProbability (r n) : Measure _).map F).real B -
    (nearestPairGapLimitLaw.map F).real B| < ε
  rw [conditionalNearestPairGapProbability_toMeasure hnr,
    measureReal_def, Measure.map_apply hF hB, measureReal_def, Measure.map_apply hF hB]
  simpa only [Real.dist_eq, abs_sub_comm, measureReal_def] using hn ⟨F ⁻¹' B, hF hB⟩

end NHBandPoisson.PlanarPoissonSample
