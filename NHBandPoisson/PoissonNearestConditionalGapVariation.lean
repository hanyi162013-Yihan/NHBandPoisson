module

public import NHBandPoisson.PoissonNearestConditionalGapLaw

/-! The conditional scaled gap law converges in total variation on
the four real coordinates as the two centers come together. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 13500000 in
theorem tendsto_integral_norm_normalizedNearestPairGapDensity_sub :
    Tendsto (fun r ↦ ∫ p in polarPairPositiveRadii,
      ‖normalizedNearestPairGapDensity r p - normalizedNearestPairGapLimitDensity p‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  let C := (4/Real.pi)⁻¹
  let c (r : ℝ) := (nearestAtomDistanceDisagreement r / r)⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hTc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 C) :=
    tendsto_nearestAtomDistanceDisagreement_div_zero_pos.inv₀ (by positivity)
  have hNorm : Tendsto (fun r ↦ ‖c r‖) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    simpa only [Real.norm_of_nonneg hC.le] using hTc.norm
  have hCbound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖c r‖ < 2*C :=
    hNorm.eventually (Iio_mem_nhds (by linarith only [hC] : C < 2*C))
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hOne : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hp : ∀ᵐ p ∂μ, p ∈ polarPairPositiveRadii := ae_restrict_mem measurableSet_polarPairPositiveRadii
  let F (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
    ‖normalizedNearestPairGapDensity r p - normalizedNearestPairGapLimitDensity p‖
  have hf (r : ℝ) : Measurable (F r) := by
    have hg : Measurable (nearestPairGapDensity r) :=
      (measurable_nearestPairPolarDensity r).comp (measurable_polarPairGapRescale r)
    exact ((hg.const_mul (c r)).sub (measurable_nearestPairGapLimitDensity.const_mul C)).norm
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖F r p‖ ≤ (3*C) * nearestPairGapEnvelope p := by
    filter_upwards [hPos, hOne, hCbound] with r hr hr₁ hc
    filter_upwards [hp] with p hp
    have hg := nearestPairGapDensity_nonneg_le hr hr₁.le hp
    have hG := nearestPairGapLimitDensity_nonneg_le hp
    have hE : 0 ≤ nearestPairGapEnvelope p := hG.1.trans hG.2
    change ‖‖c r * nearestPairGapDensity r p - C * nearestPairGapLimitDensity p‖‖ ≤ _
    rw [norm_norm]
    calc
      _ ≤ ‖c r * nearestPairGapDensity r p‖ + ‖C * nearestPairGapLimitDensity p‖ := norm_sub_le _ _
      _ = ‖c r‖ * nearestPairGapDensity r p + C * nearestPairGapLimitDensity p := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hg.1, Real.norm_of_nonneg hG.1, Real.norm_of_nonneg hC.le]
      _ ≤ (2*C)*nearestPairGapEnvelope p + C*nearestPairGapEnvelope p :=
        add_le_add (mul_le_mul hc.le hg.2 hg.1 (by positivity)) (mul_le_mul_of_nonneg_left hG.2 hC.le)
      _ = _ := by ring
  have hPt : ∀ᵐ p ∂μ, Tendsto (fun r ↦ F r p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [hp, ae_gap_ne_cos_difference] with p hp hNe
    have hG := hTc.mul (tendsto_nearestPairGapDensity hp hNe)
    have h := (hG.sub_const (C*nearestPairGapLimitDensity p)).norm
    simpa only [sub_self, norm_zero, F, normalizedNearestPairGapDensity, normalizedNearestPairGapLimitDensity, c, C] using h
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) ((3*C) * nearestPairGapEnvelope ·)
    (Eventually.of_forall fun r ↦ (hf r).aestronglyMeasurable) hb
    (integrable_nearestPairGapEnvelope.const_mul (3*C)) hPt
  simpa only [integral_zero] using h

theorem tendstoUniformly_conditionalNearestPairGapLaw :
    TendstoUniformly
      (fun r (B : {B : Set ((ℝ × ℝ) × (ℝ × ℝ)) // MeasurableSet B}) ↦
        (conditionalNearestPairGapLaw r).real B.val)
      (fun B ↦ nearestPairGapLimitLaw.real B.val) (𝓝[>] (0 : ℝ)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [hPos,
    tendsto_integral_norm_normalizedNearestPairGapDensity_sub.eventually (Iio_mem_nhds hε)] with r hr hErr B
  have hF : Integrable (normalizedNearestPairGapDensity r)
      ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii) :=
    (integrable_nearestPairGapDensity hr).const_mul (nearestAtomDistanceDisagreement r / r)⁻¹
  have hG : Integrable normalizedNearestPairGapLimitDensity
      ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii) :=
    integrable_nearestPairGapLimitDensity.const_mul (4/Real.pi)⁻¹
  rw [Real.dist_eq, real_conditionalNearestPairGapLaw_eq_integral hr B.property,
    real_nearestPairGapLimitLaw_eq_integral B.property, abs_sub_comm]
  change ‖(∫ p in B.val, normalizedNearestPairGapDensity r p ∂volume.restrict polarPairPositiveRadii) -
    ∫ p in B.val, normalizedNearestPairGapLimitDensity p ∂volume.restrict polarPairPositiveRadii‖ < ε
  rw [← integral_sub hF.integrableOn hG.integrableOn]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  exact (setIntegral_le_integral (hF.sub hG).norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans_lt hErr

end NHBandPoisson.PlanarPoissonSample
