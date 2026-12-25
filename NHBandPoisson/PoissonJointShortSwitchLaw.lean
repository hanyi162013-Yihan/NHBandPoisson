module

public import NHBandPoisson.PoissonSwitchMarkPolarLaw
public import NHBandPoisson.PoissonCenteredSpaceTimeEmpirical

/-! On a short segment with different endpoint winners, the fraction
and the ordered displacements of their mutual bisector converge
jointly. The limiting fraction is uniform and independent of the
displacements. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def gapSwitchFractionMark (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : SegmentSwitchMark :=
  (nearestPairGapBisectorFraction r p,clampedGapDisplacements r p)

theorem measurable_gapSwitchFractionMark (r : ℝ) : Measurable (gapSwitchFractionMark r) :=
  (measurable_nearestPairGapBisectorFraction r).prodMk (measurable_clampedGapDisplacements r)

def gapLimitSwitchFractionMark (p : (ℝ × ℝ) × (ℝ × ℝ)) : SegmentSwitchMark :=
  (nearestPairGapFraction p,nearestPairGapPoint 0 p)

theorem measurable_gapLimitSwitchFractionMark : Measurable gapLimitSwitchFractionMark :=
  measurable_nearestPairGapFraction.prodMk ((continuous_nearestPairGapPoint 0).measurable)

theorem map_nearestPairGapLimitLaw_switchFractionMark :
    nearestPairGapLimitLaw.map gapLimitSwitchFractionMark =
      openUnitUniform.prod poissonCenteredSwitchMarkLaw := by
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) := MeasurableEquiv.prodAssoc
  let e' : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ × ℝ) := Prod.swap
  let A := Prod.map (id : ℝ → ℝ) nearestGapAngleFraction
  let C := Prod.map (id : ℝ → ℝ) centeredSwitchPolarPair
  have hA : Measurable A := Measurable.prodMap measurable_id measurable_nearestGapAngleFraction
  have hC : Measurable C := Measurable.prodMap measurable_id continuous_centeredSwitchPolarPair.measurable
  have he' : Measurable e' := measurable_swap
  have hObs : gapLimitSwitchFractionMark =
      (((C ∘ e') ∘ MeasurableEquiv.prodAssoc.symm) ∘ A) ∘ e := by
    funext p
    exact Prod.ext rfl (nearestPairGapPoint_zero_eq_centeredSwitchPolarPair p)
  rw [hObs,← Measure.map_map ((hC.comp he').comp
      MeasurableEquiv.prodAssoc.symm.measurable |>.comp hA) e.measurable,
    map_nearestPairGapLimitLaw_prodAssoc,
    ← Measure.map_map ((hC.comp he').comp MeasurableEquiv.prodAssoc.symm.measurable) hA,
    ← Measure.map_prod_map nearestGapRadialLaw nearestGapAngularLaw
      measurable_id measurable_nearestGapAngleFraction,
    Measure.map_id,map_nearestGapAngularLaw_angleFraction,
    ← Measure.map_map (hC.comp he') MeasurableEquiv.prodAssoc.symm.measurable,
    ← Measure.prodAssoc_prod,MeasurableEquiv.map_symm_map,
    ← Measure.map_map hC he',show e' = Prod.swap from rfl,Measure.prod_swap,
    ← Measure.map_prod_map openUnitUniform (nearestGapRadialLaw.prod nearestGapAnglePairLaw)
      measurable_id continuous_centeredSwitchPolarPair.measurable,
    Measure.map_id,← poissonCenteredSwitchMarkLaw_eq_polar]

def conditionalSwitchFractionMarkProbability (r : ℝ) : ProbabilityMeasure SegmentSwitchMark :=
  (conditionalNearestPairGapProbability r).map (gapSwitchFractionMark r)

def uniformSwitchFractionMarkProbability : ProbabilityMeasure SegmentSwitchMark :=
  ⟨openUnitUniform.prod poissonCenteredSwitchMarkLaw,inferInstance⟩

theorem tendsto_conditionalSwitchFractionMarkProbability :
    Tendsto conditionalSwitchFractionMarkProbability (𝓝[>] (0:ℝ))
      (𝓝 uniformSwitchFractionMarkProbability) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  let Q : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)) := ⟨nearestPairGapLimitLaw,inferInstance⟩
  let Pₙ (n : ℕ) := conditionalSwitchFractionMarkProbability (r n)
  let Qₙ (n : ℕ) := Q.map (gapSwitchFractionMark (r n))
  have hQ : Tendsto Qₙ atTop (𝓝 uniformSwitchFractionMarkProbability) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hMap (n : ℕ) : (∫ x, f x ∂(Qₙ n : Measure SegmentSwitchMark)) =
        ∫ q, f (gapSwitchFractionMark (r n) q) ∂nearestPairGapLimitLaw :=
      integral_map (measurable_gapSwitchFractionMark (r n)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hTarget : (∫ x, f x ∂(uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark)) =
        ∫ q, f (gapLimitSwitchFractionMark q) ∂nearestPairGapLimitLaw := by
      change (∫ x, f x ∂openUnitUniform.prod poissonCenteredSwitchMarkLaw) = _
      rw [← map_nearestPairGapLimitLaw_switchFractionMark,
        integral_map measurable_gapLimitSwitchFractionMark.aemeasurable
          f.continuous.measurable.aestronglyMeasurable]
    simp only [hMap,hTarget]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    · exact Eventually.of_forall fun n ↦
        (f.continuous.measurable.comp (measurable_gapSwitchFractionMark (r n))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _
    · exact integrable_const _
    · filter_upwards [ae_nearestPairGapLimitLaw_posRange] with q hq
      exact (f.continuous.tendsto _).comp
        (((tendsto_nearestPairGapBisectorFraction hq.1 hq.2.1 hq.2.2).comp
          (hr.mono_right nhdsWithin_le_nhds)).prodMk_nhds
          ((tendsto_clampedGapDisplacements_zero q).comp hr))
  change Tendsto Pₙ atTop _
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation Pₙ Qₙ _ hQ
  intro ε hε
  have hUniform := hr.eventually (Metric.tendstoUniformly_iff.mp tendstoUniformly_conditionalNearestPairGapLaw ε hε)
  have hPos := hr.eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioi 0)
  filter_upwards [hUniform,hPos] with n hn hnr B hB
  let F := gapSwitchFractionMark (r n)
  have hF : Measurable F := measurable_gapSwitchFractionMark _
  change |((conditionalNearestPairGapProbability (r n) : Measure _).map F).real B -
    (nearestPairGapLimitLaw.map F).real B| < ε
  rw [conditionalNearestPairGapProbability_toMeasure hnr,
    measureReal_def,Measure.map_apply hF hB,measureReal_def,Measure.map_apply hF hB]
  simpa only [Real.dist_eq,abs_sub_comm,measureReal_def] using hn ⟨F ⁻¹' B,hF hB⟩

end NHBandPoisson.PlanarPoissonSample
