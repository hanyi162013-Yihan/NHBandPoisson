module

public import NHBandPoisson.PoissonNearestSmallGapDominatedLimit
public import NHBandPoisson.PoissonNearestAngularDifferenceIntegral

/-! The two-angle integral and the radial Gaussian moment give the
exact right slope of the nearest-atom disagreement probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology Classical

namespace NHBandPoisson.PlanarPoissonSample

private theorem integral_polarAngleMeasure_eq_interval (f : ℝ → ℝ) :
    (∫ θ, f θ ∂polarAngleMeasure) = ∫ θ in -Real.pi..Real.pi, f θ := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  rfl

theorem integral_radialSq_minExp :
    (∫ x in Ioi (0 : ℝ), x^2 * Real.exp (-(Real.pi*x^2))) = 1/(4*Real.pi) := by
  let H (x : ℝ) := x^2 * Real.exp (-(Real.pi*x^2))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have h := (Complex.integral_comp_polarCoord_symm
    (fun z : ℂ ↦ ‖z‖*Real.exp (-radialArea z))).trans integral_norm_exp_neg_radialArea.2
  rw [polarCoord_target] at h
  have hF : (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (‖Complex.polarCoord.symm p‖ * Real.exp (-radialArea (Complex.polarCoord.symm p)))) =
      ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, H p.1 := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change p.1 • (‖Complex.polarCoord.symm p‖ * Real.exp (-radialArea (Complex.polarCoord.symm p))) = H p.1
    unfold radialArea
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_eq_mul]
    unfold H
    ring
  rw [hF, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  change (∫ p : ℝ × ℝ, H p.1 ∂ν.prod polarAngleMeasure) = 1/2 at h
  have hProd : (∫ p : ℝ × ℝ, H p.1 ∂ν.prod polarAngleMeasure) =
      (∫ x, H x ∂ν) * (∫ _ : ℝ, (1:ℝ) ∂polarAngleMeasure) := by
    simpa only [smul_eq_mul, mul_one] using integral_prod_smul (μ := ν) (ν := polarAngleMeasure) H (fun _ ↦ (1:ℝ))
  have hAngle : (∫ _ : ℝ, (1:ℝ) ∂polarAngleMeasure) = 2*Real.pi := by
    rw [integral_const, smul_eq_mul, mul_one, polarAngleMeasure, measureReal_def,
      Measure.restrict_apply_univ, ← measureReal_def,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hProd, hAngle] at h
  change (∫ x, H x ∂ν) = _
  apply (eq_div_iff (by positivity : 4*Real.pi ≠ 0)).mpr
  linarith only [h]

private theorem integrableOn_positiveGapCut (c : ℝ) :
    Integrable ((Iio c).indicator (1 : ℝ → ℝ)) ((volume : Measure ℝ).restrict (Ioi 0)) := by
  have hFin : ((volume : Measure ℝ).restrict (Ioi 0)) (Iio c) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Iio]
    exact ne_top_of_le_ne_top (show (volume : Measure ℝ) (Icc 0 c) ≠ ∞ from measure_Icc_lt_top.ne)
      (measure_mono fun _ h ↦ ⟨h.2.le, h.1.le⟩)
  exact (integrable_indicator_iff measurableSet_Iio).mpr (integrableOn_const hFin)

theorem measurable_nearestPairGapLimitDensity : Measurable nearestPairGapLimitDensity := by
  unfold nearestPairGapLimitDensity
  apply Measurable.ite
  · exact measurableSet_lt (measurable_fst.comp measurable_snd)
      ((Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_snd)).sub
        (Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst)))
  · fun_prop
  · exact measurable_const

theorem nearestPairGapLimitDensity_nonneg_le {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ polarPairPositiveRadii) :
    0 ≤ nearestPairGapLimitDensity p ∧ nearestPairGapLimitDensity p ≤ nearestPairGapEnvelope p := by
  have hρ : 0 < p.1.1 := hp.1.1
  unfold nearestPairGapLimitDensity nearestPairGapEnvelope
  by_cases hs : p.2.1 < Real.cos p.2.2 - Real.cos p.1.2
  · have hlt : p.2.1 < 2 := hs.trans_le (by linarith only [Real.cos_le_one p.2.2, Real.neg_one_le_cos p.1.2])
    rw [ite_eq_left hs, indicator_of_mem (show p.2.1 ∈ Iio (2:ℝ) from hlt), Pi.one_apply, mul_one]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by nlinarith only [hρ]) (Real.exp_nonneg _)⟩
  · rw [ite_eq_right hs]
    exact ⟨le_rfl, mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)⟩

theorem integrable_nearestPairGapLimitDensity :
    IntegrableOn nearestPairGapLimitDensity polarPairPositiveRadii (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
  apply integrable_nearestPairGapEnvelope.mono' measurable_nearestPairGapLimitDensity.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_polarPairPositiveRadii] with p hp
  have h := nearestPairGapLimitDensity_nonneg_le hp
  rw [Real.norm_of_nonneg h.1]
  exact h.2

set_option maxHeartbeats 13500000 in
theorem integral_nearestPairGapLimitDensity :
    (∫ p in polarPairPositiveRadii, nearestPairGapLimitDensity p) = 4/Real.pi := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let P := ν.prod polarAngleMeasure
  let H (x : ℝ) := x^2 * Real.exp (-(Real.pi*x^2))
  let K (θ : ℝ) := ∫ φ, max 0 (Real.cos φ-Real.cos θ) ∂polarAngleMeasure
  have hInt : Integrable nearestPairGapLimitDensity (P.prod P) := by
    rw [← restrict_volume_polarPairPositiveRadii]
    exact integrable_nearestPairGapLimitDensity
  have hCut (c : ℝ) : (∫ s, (Iio c).indicator (1 : ℝ → ℝ) s ∂ν) = max 0 c := by
    rw [integral_indicator_one measurableSet_Iio, measureReal_def, show ν = volume.restrict (Ioi 0) from rfl,
      Measure.restrict_apply measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      ← measureReal_def, Real.volume_real_Ioo, sub_zero, max_comm]
  have hInner (x : ℝ × ℝ) : (∫ y, nearestPairGapLimitDensity (x, y) ∂P) = H x.1 * K x.2 := by
    let G (y : ℝ × ℝ) := (Iio (Real.cos y.2-Real.cos x.2)).indicator (1 : ℝ → ℝ) y.1
    have hG : Measurable G := Measurable.ite
      (measurableSet_lt measurable_fst (Real.continuous_cos.measurable.comp measurable_snd |>.sub_const _))
      measurable_const measurable_const
    have hGI : Integrable G P := by
      refine ((integrableOn_positiveGapCut 2).comp_fst polarAngleMeasure).mono' hG.aestronglyMeasurable ?_
      apply ae_of_all
      intro y
      by_cases h : y.1 < Real.cos y.2 - Real.cos x.2
      · have hlt : y.1 < 2 := h.trans_le (by linarith only [Real.cos_le_one y.2, Real.neg_one_le_cos x.2])
        rw [show G y = 1 from indicator_of_mem (show y.1 ∈ Iio (Real.cos y.2 - Real.cos x.2) from h) _, indicator_of_mem (show y.1 ∈ Iio (2:ℝ) from hlt)]
        simp
      · rw [show G y = 0 from indicator_of_notMem (show y.1 ∉ Iio (Real.cos y.2 - Real.cos x.2) from h) _, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hg (y : ℝ × ℝ) : nearestPairGapLimitDensity (x, y) = H x.1 * G y := by
      by_cases h : y.1 < Real.cos y.2 - Real.cos x.2
      · rw [show G y = 1 from indicator_of_mem (show y.1 ∈ Iio (Real.cos y.2 - Real.cos x.2) from h) _, mul_one]
        exact ite_eq_left h
      · rw [show G y = 0 from indicator_of_notMem (show y.1 ∉ Iio (Real.cos y.2 - Real.cos x.2) from h) _, mul_zero]
        exact ite_eq_right h
    simp_rw [hg]
    rw [integral_const_mul, integral_prod_symm G hGI]
    congr with φ
    exact hCut (Real.cos φ - Real.cos x.2)
  change (∫ p, nearestPairGapLimitDensity p ∂volume.restrict polarPairPositiveRadii) = _
  rw [restrict_volume_polarPairPositiveRadii, integral_prod _ hInt]
  simp_rw [hInner]
  have hProd : (∫ x : ℝ × ℝ, H x.1 * K x.2 ∂P) =
      (∫ x, H x ∂ν) * (∫ θ, K θ ∂polarAngleMeasure) := by
    exact integral_prod_smul (μ := ν) (ν := polarAngleMeasure) H K
  have hAngle : (∫ θ, K θ ∂polarAngleMeasure) = 16 := by
    simp_rw [K, integral_polarAngleMeasure_eq_interval]
    exact integral_integral_cos_sub_cos_positivePart
  rw [hProd, hAngle, show (∫ x, H x ∂ν) = 1/(4*Real.pi) from integral_radialSq_minExp]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem tendsto_nearestAtomDistanceDisagreement_div_zero_pos :
    Tendsto (fun r ↦ nearestAtomDistanceDisagreement r / r) (𝓝[>] (0 : ℝ)) (𝓝 (4/Real.pi)) := by
  rw [← integral_nearestPairGapLimitDensity]
  exact tendsto_nearestAtomDistanceDisagreement_div_integral

end NHBandPoisson.PlanarPoissonSample
