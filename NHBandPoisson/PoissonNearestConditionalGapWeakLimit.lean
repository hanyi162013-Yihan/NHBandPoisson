module

public import NHBandPoisson.PoissonNearestConditionalGapVariation
public import NHBandPoisson.ConditionedObservationLaw

/-! The conditional gap law also converges in the weak topology
on probability measures, so it can be used as a matrix limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def conditionalNearestPairGapProbability (r : ℝ) : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  conditionedObservationLaw law
    ((measurable_nearestPairGapCoordinates r).comp (measurable_nearestPairAt 0 (r : ℂ)))
    (distinctNearestPairEvent 0 (r : ℂ))

theorem conditionalNearestPairGapProbability_toMeasure {r : ℝ} (hr : 0 < r) :
    (conditionalNearestPairGapProbability r : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = conditionalNearestPairGapLaw r := by
  have hNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
  have hPos := real_distinctNearestPairEvent_pos hNe
  have hD : law (distinctNearestPairEvent 0 (r : ℂ)) ≠ 0 :=
    fun hz ↦ hPos.ne' (by simp [measureReal_def, hz])
  exact conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD

theorem conditionalNearestPairGapLaw_eq_withDensity {r : ℝ} (hr : 0 < r) :
    conditionalNearestPairGapLaw r =
      ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).withDensity
        (fun p ↦ ENNReal.ofReal (normalizedNearestPairGapDensity r p)) := by
  let D := distinctNearestPairEvent 0 (r : ℂ)
  let c := (nearestAtomDistanceDisagreement r/r)⁻¹
  have hNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
  have hPos : 0 < law.real D := real_distinctNearestPairEvent_pos hNe
  have hD : law D ≠ 0 := fun hz ↦ hPos.ne' (by simp [measureReal_def, hz])
  have hReal : law.real D = nearestAtomDistanceDisagreement r := by
    rw [show D = distinctNearestPairEvent 0 (r : ℂ) from rfl, real_distinctNearestPairEvent_eq,
      dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rfl
  have hc : 0 ≤ c := by unfold c; rw [← hReal]; positivity
  have hCoeff : (law D)⁻¹ * ENNReal.ofReal r = ENNReal.ofReal c := by
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hD) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hc,
      ← measureReal_def, hReal]
    change (nearestAtomDistanceDisagreement r)⁻¹ * r = (nearestAtomDistanceDisagreement r/r)⁻¹
    rw [inv_div, div_eq_inv_mul]
  have hg : Measurable (nearestPairGapDensity r) :=
    (measurable_nearestPairPolarDensity r).comp (measurable_polarPairGapRescale r)
  rw [conditionalNearestPairGapLaw, map_cond_law_nearestPairGapCoordinates_eq_withDensity hr]
  change ((law D)⁻¹ * ENNReal.ofReal r) •
    (volume.restrict polarPairPositiveRadii).withDensity (fun p ↦ ENNReal.ofReal (nearestPairGapDensity r p)) = _
  rw [hCoeff, ← withDensity_smul _ hg.ennreal_ofReal]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul hc).symm

private theorem integral_withDensity_ofReal_of_ae_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℝ} (hg : Measurable g) (h₀ : 0 ≤ᵐ[μ] g) (f : X → ℝ) :
    (∫ p, f p ∂μ.withDensity (fun p ↦ ENNReal.ofReal (g p))) = ∫ p, g p * f p ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (h₀.mono fun p hp ↦ ?_)
  change (ENNReal.ofReal (g p)).toReal * f p = _
  rw [ENNReal.toReal_ofReal hp]

set_option maxHeartbeats 13500000 in
theorem tendsto_conditionalNearestPairGapProbability :
    Tendsto conditionalNearestPairGapProbability (𝓝[>] (0 : ℝ))
      (𝓝 (⟨nearestPairGapLimitLaw, inferInstance⟩ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ)))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  let g := normalizedNearestPairGapLimitDensity
  let h := normalizedNearestPairGapDensity
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hμ : ∀ᵐ p ∂μ, p ∈ polarPairPositiveRadii := ae_restrict_mem measurableSet_polarPairPositiveRadii
  have hG : Measurable g := measurable_nearestPairGapLimitDensity.const_mul _
  have hG₀ : 0 ≤ᵐ[μ] g := hμ.mono fun _ hp ↦ mul_nonneg (by positivity) (nearestPairGapLimitDensity_nonneg_le hp).1
  have hGI : Integrable g μ := integrable_nearestPairGapLimitDensity.const_mul _
  have hFI : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖f‖ := ae_of_all _ f.norm_coe_le_norm
  have hΔ : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (∫ p, f p ∂(conditionalNearestPairGapProbability r : Measure _))
      (∫ p, f p ∂nearestPairGapLimitLaw) ≤ ‖f‖ * (∫ p, ‖h r p-g p‖ ∂μ) := by
    filter_upwards [hPos] with r hr
    have hH : Measurable (h r) :=
      ((measurable_nearestPairPolarDensity r).comp (measurable_polarPairGapRescale r)).const_mul _
    have hH₀ : 0 ≤ᵐ[μ] h r := by
      filter_upwards [hμ] with p hp
      have hρ : 0 < p.1.1 := hp.1.1
      have hS : 0 < p.2.1 := hp.2.1
      have hQ : 0 ≤ nearestAtomDistanceDisagreement r := by
        have hC : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
        have hp := real_distinctNearestPairEvent_pos hC
        rw [real_distinctNearestPairEvent_eq, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le] at hp
        exact hp.le
      change 0 ≤ (nearestAtomDistanceDisagreement r/r)⁻¹ * nearestPairGapDensity r p
      rw [nearestPairGapDensity_eq_if hr hp]
      split <;> positivity
    have hHI : Integrable (h r) μ := (integrable_nearestPairGapDensity hr).const_mul _
    have hFMeas := f.continuous.measurable.aestronglyMeasurable (μ := μ)
    rw [conditionalNearestPairGapProbability_toMeasure hr, conditionalNearestPairGapLaw_eq_withDensity hr,
      nearestPairGapLimitLaw, integral_withDensity_ofReal_of_ae_nonneg μ hH hH₀,
      integral_withDensity_ofReal_of_ae_nonneg μ hG hG₀,
      Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hHI.mul_bdd hFMeas hFI) (hGI.mul_bdd hFMeas hFI)]
    simp_rw [← sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae ((hHI.sub hGI).mul_bdd hFMeas hFI).norm ((hHI.sub hGI).norm.const_mul _)
    exact hFI.mono fun p hp ↦ by
      change ‖(h r p-g p)*f p‖ ≤ ‖f‖ * ‖h r p-g p‖
      rw [norm_mul, mul_comm ‖f‖]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hLim := tendsto_integral_norm_normalizedNearestPairGapDensity_sub.const_mul ‖f‖
  have hZ : (‖f‖ * (0 : ℝ)) < ε := by simpa using hε
  filter_upwards [hΔ, hLim.eventually (Iio_mem_nhds hZ)] with r hr hεr
  exact hr.trans_lt hεr

end NHBandPoisson.PlanarPoissonSample
