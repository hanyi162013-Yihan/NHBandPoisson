module

public import NHBandPoisson.PoissonNearestConditionalGapLaw

/-! In the change-of-nearest-atom limit the common radius is independent
of the two angular coordinates and the scaled radial gap. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def nearestGapRadialLaw : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun x ↦ ENNReal.ofReal (4*Real.pi * (x^2 * Real.exp (-(Real.pi*x^2)))))

def nearestGapAngularWeight (p : ℝ × (ℝ × ℝ)) : ℝ :=
  if p.2.1 < Real.cos p.2.2 - Real.cos p.1 then 1/16 else 0

def nearestGapAngularLaw : Measure (ℝ × (ℝ × ℝ)) :=
  (polarAngleMeasure.prod (((volume : Measure ℝ).restrict (Ioi 0)).prod polarAngleMeasure)).withDensity
    (fun p ↦ ENNReal.ofReal (nearestGapAngularWeight p))

theorem measurable_nearestGapAngularWeight : Measurable nearestGapAngularWeight := by
  unfold nearestGapAngularWeight
  exact Measurable.ite
    (measurableSet_lt (measurable_fst.comp measurable_snd)
      ((Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_snd)).sub
        (Real.continuous_cos.measurable.comp measurable_fst))) measurable_const measurable_const

set_option maxHeartbeats 9500000 in
theorem map_nearestPairGapLimitLaw_prodAssoc :
    nearestPairGapLimitLaw.map (MeasurableEquiv.prodAssoc :
      ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))) =
      nearestGapRadialLaw.prod nearestGapAngularLaw := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let P := ν.prod polarAngleMeasure
  let A := polarAngleMeasure.prod P
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) := MeasurableEquiv.prodAssoc
  let f (x : ℝ) := ENNReal.ofReal (4*Real.pi * (x^2 * Real.exp (-(Real.pi*x^2))))
  let g (p : ℝ × (ℝ × ℝ)) := ENNReal.ofReal (nearestGapAngularWeight p)
  let H (p : ℝ × (ℝ × (ℝ × ℝ))) := f p.1 * g p.2
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := measurable_nearestGapAngularWeight.ennreal_ofReal
  have hH : Measurable H := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hE : MeasurePreserving e (P.prod P) (ν.prod A) := measurePreserving_prodAssoc ν polarAngleMeasure P
  have hD : nearestPairGapLimitLaw = (P.prod P).withDensity (fun p ↦ H (e p)) := by
    rw [nearestPairGapLimitLaw, restrict_volume_polarPairPositiveRadii]
    congr 1
    funext p
    change ENNReal.ofReal (normalizedNearestPairGapLimitDensity p) = H (e p)
    unfold normalizedNearestPairGapLimitDensity nearestPairGapLimitDensity H f g nearestGapAngularWeight
    change ENNReal.ofReal ((4/Real.pi)⁻¹ * if p.2.1 < Real.cos p.2.2 - Real.cos p.1.2 then
        p.1.1^2*Real.exp (-(Real.pi*p.1.1^2)) else 0) =
      ENNReal.ofReal (4*Real.pi * (p.1.1^2*Real.exp (-(Real.pi*p.1.1^2)))) *
        ENNReal.ofReal (if p.2.1 < Real.cos p.2.2 - Real.cos p.1.2 then 1/16 else 0)
    split_ifs with hp
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero]
      <;> ring
    · simp
  change nearestPairGapLimitLaw.map e = (ν.withDensity f).prod (A.withDensity g)
  rw [hD, map_withDensity_comp_measurable _ e.measurable hH, hE.map_eq, prod_withDensity hf hg]

instance : IsProbabilityMeasure nearestGapRadialLaw := by
  let H (x : ℝ) := x^2 * Real.exp (-(Real.pi*x^2))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : Integrable H ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by norm_num : (-1 : ℝ) < 2)
    simpa only [H, ν, IntegrableOn, Real.rpow_two, neg_mul] using h
  have hP : 0 ≤ᵐ[ν] fun x ↦ 4*Real.pi*H x := ae_of_all _ fun x ↦ by unfold H; positivity
  constructor
  rw [nearestGapRadialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul (4*Real.pi)) hP, integral_const_mul]
  change ENNReal.ofReal (4*Real.pi * (∫ x, H x ∂ν)) = 1
  rw [show (∫ x, H x ∂ν) = 1/(4*Real.pi) from integral_radialSq_minExp,
    mul_one_div_cancel (by positivity : 4*Real.pi ≠ 0), ENNReal.ofReal_one]

instance : IsProbabilityMeasure nearestGapAngularLaw := by
  haveI : SigmaFinite nearestGapAngularLaw := by
    unfold nearestGapAngularLaw
    infer_instance
  have h := congrArg (fun μ : Measure (ℝ × (ℝ × (ℝ × ℝ))) ↦ μ univ) map_nearestPairGapLimitLaw_prodAssoc
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable MeasurableSet.univ,
    preimage_univ, measure_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
  exact ⟨h.symm⟩

end NHBandPoisson.PlanarPoissonSample
