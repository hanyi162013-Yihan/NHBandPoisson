module

public import NHBandPoisson.PoissonSwitchDisplacementWindow
public import NHBandPoisson.PoissonNearestPairBisectorLimit

/-! Conditional on a change of the endpoint winner, the centered
endpoint pair converges to the equal-radius polar gap limit. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem nearestPairGapPoint_coordinates {r : ℝ} (hr : 0 < r) (p : ℂ × ℂ) :
    nearestPairGapPoint r (nearestPairGapCoordinates r p) = p := by
  simp only [nearestPairGapPoint,nearestPairGapCoordinates,Complex.polarCoord_apply]
  have h : ‖p.1‖+r*((‖p.2‖-‖p.1‖)/r) = ‖p.2‖ := by
    field_simp [hr.ne']
    ring
  rw [h]
  simp only [Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin,
    Complex.norm_mul_cos_add_sin_mul_I,Prod.mk.eta]

theorem continuous_nearestPairGapPoint_parameter (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    Continuous (fun r : ℝ ↦ nearestPairGapPoint r p) := by
  simp only [nearestPairGapPoint,Complex.polarCoord_symm_apply]
  fun_prop

theorem continuous_nearestPairGapPoint (r : ℝ) : Continuous (nearestPairGapPoint r) := by
  change Continuous (fun p ↦ nearestPairGapPoint r p)
  simp only [nearestPairGapPoint,Complex.polarCoord_symm_apply]
  fun_prop

def clampedGapDisplacements (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ :=
  clampedSwitchDisplacements r (nearestPairGapPoint r p)

theorem measurable_clampedGapDisplacements (r : ℝ) : Measurable (clampedGapDisplacements r) :=
  (measurable_clampedSwitchDisplacements r).comp ((continuous_nearestPairGapPoint r).measurable)

theorem tendsto_clampedGapDisplacements_zero (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    Tendsto (fun r : ℝ ↦ clampedGapDisplacements r p) (𝓝[>] (0:ℝ)) (𝓝 (nearestPairGapPoint 0 p)) := by
  have hRaw : Tendsto (fun r : ℝ ↦ nearestPairGapPoint r p) (𝓝[>] (0:ℝ)) (𝓝 (nearestPairGapPoint 0 p)) :=
    ((continuous_nearestPairGapPoint_parameter p).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hRaw (ε/2) he,nhdsWithin_le_nhds (Iio_mem_nhds he),
    (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi 0)] with r hNear hSmall hr
  have hClose := dist_clampedSwitchDisplacements_le (show 0 ≤ r from hr.le) (nearestPairGapPoint r p)
  exact (dist_triangle _ (nearestPairGapPoint r p) _).trans_lt (by
    change r < ε/2 at hSmall
    change dist (clampedGapDisplacements r p) (nearestPairGapPoint r p) ≤ r at hClose
    linarith)

def conditionalSwitchEndpointDisplacementProbability (r : ℝ) : ProbabilityMeasure (ℂ × ℂ) :=
  conditionedObservationLaw law (measurable_switchEndpointDisplacements r) (distinctNearestPairEvent 0 (r:ℂ))

def nearestGapLimitDisplacementProbability : ProbabilityMeasure (ℂ × ℂ) :=
  ProbabilityMeasure.map (⟨nearestPairGapLimitLaw,inferInstance⟩ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)))
    (nearestPairGapPoint 0)

theorem conditionalSwitchEndpointDisplacementProbability_toMeasure {r : ℝ} (hr : 0 < r) :
    (conditionalSwitchEndpointDisplacementProbability r : Measure (ℂ × ℂ)) =
      (cond law (distinctNearestPairEvent 0 (r:ℂ))).map (switchEndpointDisplacements r) := by
  have hNe : (0:ℂ) ≠ (r:ℂ) := by exact_mod_cast hr.ne'.symm
  have hD := real_distinctNearestPairEvent_pos hNe
  have hN : law (distinctNearestPairEvent 0 (r:ℂ)) ≠ 0 := fun h ↦ hD.ne' (by simp [measureReal_def,h])
  exact conditionedObservationLaw_toMeasure_of_ne_zero _ _ hN

theorem conditionalSwitchEndpointDisplacementProbability_eq_map {r : ℝ} (hr : 0 < r) :
    conditionalSwitchEndpointDisplacementProbability r =
      (conditionalNearestPairGapProbability r).map (clampedGapDisplacements r) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionalSwitchEndpointDisplacementProbability_toMeasure hr]
  change (cond law (distinctNearestPairEvent 0 (r:ℂ))).map (switchEndpointDisplacements r) =
    (conditionalNearestPairGapProbability r : Measure _).map (clampedGapDisplacements r)
  rw [conditionalNearestPairGapProbability_toMeasure hr,conditionalNearestPairGapLaw,
    Measure.map_map (measurable_clampedGapDisplacements r)
      ((measurable_nearestPairGapCoordinates r).comp (measurable_nearestPairAt _ _))]
  congr 1
  funext p
  change _ = clampedSwitchDisplacements r (nearestPairGapPoint r
    (nearestPairGapCoordinates r (nearestPairAt 0 (r:ℂ) p)))
  rw [nearestPairGapPoint_coordinates hr]
  rfl

set_option maxHeartbeats 16000000 in
theorem tendsto_conditionalSwitchEndpointDisplacementProbability :
    Tendsto conditionalSwitchEndpointDisplacementProbability (𝓝[>] (0:ℝ))
      (𝓝 nearestGapLimitDisplacementProbability) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  let Q : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)) := ⟨nearestPairGapLimitLaw,inferInstance⟩
  let Pₙ (n : ℕ) := conditionalSwitchEndpointDisplacementProbability (r n)
  let Qₙ (n : ℕ) := Q.map (clampedGapDisplacements (r n))
  have hQ : Tendsto Qₙ atTop (𝓝 nearestGapLimitDisplacementProbability) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hMap (n : ℕ) : (∫ x, f x ∂(Qₙ n : Measure (ℂ × ℂ))) =
        ∫ q, f (clampedGapDisplacements (r n) q) ∂nearestPairGapLimitLaw :=
      integral_map (measurable_clampedGapDisplacements (r n)).aemeasurable f.continuous.measurable.aestronglyMeasurable
    have hLim : (∫ x, f x ∂(nearestGapLimitDisplacementProbability : Measure (ℂ × ℂ))) =
        ∫ q, f (nearestPairGapPoint 0 q) ∂nearestPairGapLimitLaw :=
      integral_map ((continuous_nearestPairGapPoint 0).measurable).aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp only [hMap,hLim]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    · exact Eventually.of_forall fun n ↦
        (f.continuous.measurable.comp (measurable_clampedGapDisplacements (r n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun q ↦ f.norm_coe_le_norm _
    · exact integrable_const _
    · exact ae_of_all _ fun q ↦ (f.continuous.tendsto _).comp
        ((tendsto_clampedGapDisplacements_zero q).comp hr)
  change Tendsto Pₙ atTop _
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation Pₙ Qₙ _ hQ
  intro ε hε
  have hUniform := hr.eventually (Metric.tendstoUniformly_iff.mp tendstoUniformly_conditionalNearestPairGapLaw ε hε)
  have hPos := hr.eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioi 0)
  filter_upwards [hUniform,hPos] with n hn hnr B hB
  let F := clampedGapDisplacements (r n)
  have hF : Measurable F := measurable_clampedGapDisplacements _
  have hEq : Pₙ n = (conditionalNearestPairGapProbability (r n)).map F :=
    conditionalSwitchEndpointDisplacementProbability_eq_map hnr
  rw [hEq]
  change |((conditionalNearestPairGapProbability (r n) : Measure _).map F).real B -
    (nearestPairGapLimitLaw.map F).real B| < ε
  rw [conditionalNearestPairGapProbability_toMeasure hnr,
    measureReal_def,Measure.map_apply hF hB,measureReal_def,Measure.map_apply hF hB]
  simpa only [Real.dist_eq,abs_sub_comm,measureReal_def] using hn ⟨F ⁻¹' B,hF hB⟩

end NHBandPoisson.PlanarPoissonSample
