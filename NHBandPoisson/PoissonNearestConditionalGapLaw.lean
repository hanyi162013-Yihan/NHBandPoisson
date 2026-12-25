module

public import NHBandPoisson.PoissonNearestGapCoordinateLaw
public import NHBandPoisson.PoissonNearestSmallSeparationRate

/-! The transformed conditional law at positive separation and its
limiting probability density on positive polar radii and scaled gap. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def conditionalNearestPairGapLaw (r : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ProbabilityTheory.cond law (distinctNearestPairEvent 0 (r : ℂ))).map
    (nearestPairGapCoordinates r ∘ nearestPairAt 0 (r : ℂ))

def normalizedNearestPairGapDensity (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (nearestAtomDistanceDisagreement r / r)⁻¹ * nearestPairGapDensity r p

def normalizedNearestPairGapLimitDensity (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (4/Real.pi)⁻¹ * nearestPairGapLimitDensity p

def nearestPairGapLimitLaw : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).withDensity
    (fun p ↦ ENNReal.ofReal (normalizedNearestPairGapLimitDensity p))

theorem integrable_nearestPairGapDensity {r : ℝ} (hr : 0 < r) :
    IntegrableOn (nearestPairGapDensity r) polarPairPositiveRadii (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  let f := nearestPairGapDensity r
  have hf : Measurable f := (measurable_nearestPairPolarDensity r).comp (measurable_polarPairGapRescale r)
  have hNonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_polarPairPositiveRadii] with p hp
    have hρ : 0 < p.1.1 := hp.1.1
    have hs : 0 < p.2.1 := hp.2.1
    rw [show f p = nearestPairGapDensity r p from rfl, nearestPairGapDensity_eq_if hr hp]
    split <;> positivity
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩
  have hJ : Measurable (nearestPairGapPoint r) :=
    measurePreserving_complexPolarPairSymm.measurable.comp (measurable_polarPairGapRescale r)
  have hMap := congrArg (fun ν : Measure (ℂ × ℂ) ↦ ν univ) (map_gapPoint_withDensity_nearestPairGapDensity hr)
  simp only [Measure.map_apply hJ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul,
    ← map_restrict_law_distinctNearestPair_eq_withDensity] at hMap
  change (∫⁻ p, ENNReal.ofReal (nearestPairGapDensity r p) ∂μ) < ∞
  rw [hMap]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem real_conditionalNearestPairGapLaw_eq_integral {r : ℝ} (hr : 0 < r)
    {B : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hB : MeasurableSet B) :
    (conditionalNearestPairGapLaw r).real B =
      ∫ p in B, normalizedNearestPairGapDensity r p ∂volume.restrict polarPairPositiveRadii := by
  let μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii
  let D := distinctNearestPairEvent 0 (r : ℂ)
  have hInt : Integrable (nearestPairGapDensity r) μ := integrable_nearestPairGapDensity hr
  have hNonneg : 0 ≤ᵐ[μ.restrict B] nearestPairGapDensity r := by
    have hP : ∀ᵐ p ∂μ.restrict B, p ∈ polarPairPositiveRadii :=
      ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_polarPairPositiveRadii)
    filter_upwards [hP] with p hp
    have hρ : 0 < p.1.1 := hp.1.1
    have hs : 0 < p.2.1 := hp.2.1
    rw [nearestPairGapDensity_eq_if hr hp]
    split <;> positivity
  have hD : law.real D = nearestAtomDistanceDisagreement r := by
    rw [show D = distinctNearestPairEvent 0 (r : ℂ) from rfl, real_distinctNearestPairEvent_eq,
      dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rfl
  have hC : ((law D)⁻¹ * ENNReal.ofReal r).toReal = (nearestAtomDistanceDisagreement r/r)⁻¹ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, ← measureReal_def, hD,
      inv_div, div_eq_inv_mul]
  rw [conditionalNearestPairGapLaw, map_cond_law_nearestPairGapCoordinates_eq_withDensity hr,
    measureReal_def, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB, ENNReal.toReal_mul]
  change ((law D)⁻¹ * ENNReal.ofReal r).toReal * (∫⁻ p in B, ENNReal.ofReal (nearestPairGapDensity r p) ∂μ).toReal = _
  rw [hC, ← integral_eq_lintegral_of_nonneg_ae hNonneg hInt.integrableOn.aestronglyMeasurable]
  unfold normalizedNearestPairGapDensity
  rw [integral_const_mul]

theorem real_nearestPairGapLimitLaw_eq_integral {B : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hB : MeasurableSet B) :
    nearestPairGapLimitLaw.real B =
      ∫ p in B, normalizedNearestPairGapLimitDensity p ∂volume.restrict polarPairPositiveRadii := by
  rw [nearestPairGapLimitLaw, measureReal_def, withDensity_apply _ hB]
  have hP : ∀ᵐ p ∂((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict polarPairPositiveRadii).restrict B,
      p ∈ polarPairPositiveRadii :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_polarPairPositiveRadii)
  refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
  · exact hP.mono fun p hp ↦ mul_nonneg (by positivity) (nearestPairGapLimitDensity_nonneg_le hp).1
  · exact (integrable_nearestPairGapLimitDensity.const_mul _).integrableOn.aestronglyMeasurable

instance : IsProbabilityMeasure nearestPairGapLimitLaw := by
  have h := real_nearestPairGapLimitLaw_eq_integral (B := univ) MeasurableSet.univ
  rw [setIntegral_univ] at h
  change nearestPairGapLimitLaw.real univ = ∫ p in polarPairPositiveRadii,
    (4/Real.pi)⁻¹ * nearestPairGapLimitDensity p at h
  rw [integral_const_mul, integral_nearestPairGapLimitDensity, inv_mul_cancel₀ (by positivity : 4/Real.pi ≠ 0)] at h
  refine ⟨?_⟩
  have hFin : nearestPairGapLimitLaw univ ≠ ∞ := by
    intro hTop
    simp [measureReal_def, hTop] at h
  exact (ENNReal.toReal_eq_toReal_iff' hFin ENNReal.one_ne_top).mp (by simpa [measureReal_def] using h)

end NHBandPoisson.PlanarPoissonSample
