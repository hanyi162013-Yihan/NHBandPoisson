module

public import NHBandPoisson.PoissonNearestGapLimitFactorization
public import NHBandPoisson.OpenUnitUniformScaling

/-! Dividing the scaled radial gap by its angular range gives a
uniform fraction independent of the angles in the conditional limit. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def nearestGapAnglePairLaw : Measure (ℝ × ℝ) :=
  (polarAngleMeasure.prod polarAngleMeasure).withDensity
    (fun p ↦ ENNReal.ofReal ((Real.cos p.2 - Real.cos p.1)/16))

def nearestGapAngleFraction (p : ℝ × (ℝ × ℝ)) : (ℝ × ℝ) × ℝ :=
  ((p.1, p.2.2), p.2.1 / (Real.cos p.2.2 - Real.cos p.1))

theorem measurable_nearestGapAngleFraction : Measurable nearestGapAngleFraction := by
  unfold nearestGapAngleFraction
  fun_prop

private theorem lintegral_nearestGapFraction_slice (θ φ : ℝ) (f : ((ℝ × ℝ) × ℝ) → ℝ≥0∞)
    (hF : Measurable f) :
    (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (nearestGapAngularWeight (θ, s, φ)) *
      f (nearestGapAngleFraction (θ, s, φ))) =
      ENNReal.ofReal ((Real.cos φ - Real.cos θ)/16) * (∫⁻ t, f ((θ, φ), t) ∂openUnitUniform) := by
  let d := Real.cos φ - Real.cos θ
  let g (t : ℝ) := f ((θ, φ), t)
  have hg : Measurable g := hF.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (if s < d then 1/16 else 0) * g (s/d)) =
    ENNReal.ofReal (d/16) * (∫⁻ t, g t ∂openUnitUniform)
  have hIndicator : (fun s : ℝ ↦ ENNReal.ofReal (if s < d then 1/16 else 0) * g (s/d)) =
      (Iio d).indicator (fun s ↦ ENNReal.ofReal (1/16) * g (s/d)) := by
    funext s
    by_cases hs : s < d <;> simp [hs, Set.indicator, mem_Iio]
  rw [hIndicator, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi]
  by_cases hd : 0 < d
  · have hDiv : Measurable (fun s : ℝ ↦ s/d) := measurable_id.div_const d
    have hConst :
        (∫⁻ s : ℝ in Ioo 0 d, ENNReal.ofReal (1/16) * g (s/d)) =
          ENNReal.ofReal (1/16) * (∫⁻ s : ℝ in Ioo 0 d, g (s/d)) :=
      lintegral_const_mul _ (hg.comp hDiv)
    have hPull : (∫⁻ s : ℝ in Ioo 0 d, g (s/d)) =
        ∫⁻ t, g t ∂((volume : Measure ℝ).restrict (Ioo 0 d)).map (fun s : ℝ ↦ s/d) :=
      (lintegral_map hg hDiv).symm
    rw [hConst, hPull, map_volume_openInterval_div hd, lintegral_smul_measure, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1/16 : ℝ))]
    rw [show (1/16 : ℝ)*d = d/16 by ring]
  · rw [Ioo_eq_empty_of_le (le_of_not_gt hd), Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) (by norm_num)), zero_mul]

set_option maxHeartbeats 6500000 in
theorem map_nearestGapAngularLaw_angleFraction :
    nearestGapAngularLaw.map nearestGapAngleFraction = nearestGapAnglePairLaw.prod openUnitUniform := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let α := polarAngleMeasure
  let w (p : ℝ × (ℝ × ℝ)) := ENNReal.ofReal (nearestGapAngularWeight p)
  let k (p : ℝ × ℝ) := ENNReal.ofReal ((Real.cos p.2 - Real.cos p.1)/16)
  have hw : Measurable w := measurable_nearestGapAngularWeight.ennreal_ofReal
  have hk : Measurable k := by unfold k; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  let F (p : ℝ × (ℝ × ℝ)) := w p * f (nearestGapAngleFraction p)
  have hObs : Measurable (fun p ↦ f (nearestGapAngleFraction p)) := hf.comp measurable_nearestGapAngleFraction
  have hF : Measurable F := hw.mul hObs
  change (∫⁻ p, f p ∂((α.prod (ν.prod α)).withDensity w).map nearestGapAngleFraction) =
    ∫⁻ p, f p ∂((α.prod α).withDensity k).prod openUnitUniform
  rw [lintegral_map hf measurable_nearestGapAngleFraction, lintegral_withDensity_eq_lintegral_mul _ hw hObs]
  change (∫⁻ p, F p ∂α.prod (ν.prod α)) = _
  have hInner : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ t, f (p,t) ∂openUnitUniform) := hf.lintegral_prod_right'
  rw [lintegral_prod F hF.aemeasurable, lintegral_prod f hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hk hInner]
  have hR : Measurable (fun p : ℝ × ℝ ↦ k p * ∫⁻ t, f (p, t) ∂openUnitUniform) :=
    hk.mul hInner
  change _ = ∫⁻ p : ℝ × ℝ, (k p * ∫⁻ t, f (p, t) ∂openUnitUniform) ∂α.prod α
  rw [lintegral_prod _ hR.aemeasurable]
  apply lintegral_congr
  intro θ
  have hFθ : Measurable (fun p : ℝ × ℝ ↦ F (θ, p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p, F (θ,p) ∂ν.prod α) = _
  rw [lintegral_prod_symm _ hFθ.aemeasurable]
  apply lintegral_congr
  intro φ
  exact lintegral_nearestGapFraction_slice θ φ f hf

instance : IsProbabilityMeasure nearestGapAnglePairLaw := by
  have h := congrArg (fun μ : Measure ((ℝ × ℝ) × ℝ) ↦ μ univ) map_nearestGapAngularLaw_angleFraction
  rw [Measure.map_apply measurable_nearestGapAngleFraction MeasurableSet.univ,
    preimage_univ, measure_univ, ← univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := openUnitUniform), mul_one] at h
  exact ⟨h.symm⟩

theorem map_nearestGapAngularLaw_fraction :
    nearestGapAngularLaw.map (Prod.snd ∘ nearestGapAngleFraction) = openUnitUniform := by
  rw [← Measure.map_map measurable_snd measurable_nearestGapAngleFraction,
    map_nearestGapAngularLaw_angleFraction, Measure.map_snd_prod, measure_univ, one_smul]

def nearestPairGapFraction (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.2.1 / (Real.cos p.2.2 - Real.cos p.1.2)

theorem measurable_nearestPairGapFraction : Measurable nearestPairGapFraction := by
  unfold nearestPairGapFraction
  fun_prop

theorem map_nearestPairGapLimitLaw_fraction :
    nearestPairGapLimitLaw.map nearestPairGapFraction = openUnitUniform := by
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) := MeasurableEquiv.prodAssoc
  have hMap : nearestPairGapLimitLaw.map e = nearestGapRadialLaw.prod nearestGapAngularLaw :=
    map_nearestPairGapLimitLaw_prodAssoc
  have hFrac : nearestPairGapFraction = ((Prod.snd ∘ nearestGapAngleFraction) ∘ Prod.snd) ∘ e := rfl
  rw [hFrac, ← Measure.map_map ((measurable_snd.comp measurable_nearestGapAngleFraction).comp measurable_snd)
    e.measurable, hMap, ← Measure.map_map (measurable_snd.comp measurable_nearestGapAngleFraction) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, map_nearestGapAngularLaw_fraction]

end NHBandPoisson.PlanarPoissonSample
