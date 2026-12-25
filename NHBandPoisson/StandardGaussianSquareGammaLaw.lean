module

public import NHBandPoisson.GaussianRadial
public import NHBandPoisson.RealShapeGammaMoments
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Squaring a standard real Gaussian gives the gamma law with
shape one half and rate one half. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem lintegral_even_volume_eq_two_Ioi {H : ℝ → ℝ≥0∞} (hH : Measurable H)
    (hEven : ∀ r, H (-r) = H r) :
    (∫⁻ x, H x) = 2*(∫⁻ x in Ioi (0:ℝ), H x) := by
  have hNonzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  have hEq : (Iic (0:ℝ)) =ᵐ[(volume : Measure ℝ)] Iio 0 := by
    filter_upwards [hNonzero] with x hx
    apply propext
    exact ⟨fun h ↦ lt_of_le_of_ne h hx, le_of_lt⟩
  have hPre : (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    exact neg_pos
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (s := Ioi 0) measurableSet_Ioi hH
  change (∫⁻ x in (fun x : ℝ ↦ -x) ⁻¹' Ioi 0, H (-x)) = _ at h
  simp_rw [hPre, hEven] at h
  rw [← lintegral_add_compl _ measurableSet_Ioi,compl_Ioi, setLIntegral_congr hEq,h,two_mul]

private theorem gammaPDF_half_square_mul_jacobian {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (2*x) * gammaPDF (1/2) (1/2) (x^2) = 2*gaussianPDF 0 1 x := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hC : (1/2:ℝ)^(1/2:ℝ)/Real.Gamma (1/2) = (Real.sqrt (2*Real.pi))⁻¹ := by
    rw [← Real.sqrt_eq_rpow,Real.Gamma_one_half_eq,Real.sqrt_div zero_le_one,
      Real.sqrt_one,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp [hπ.ne',h₂.ne']
  rw [gammaPDF_of_nonneg (sq_nonneg x), gaussianPDF_def, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*x)]
  have hTwo : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
  rw [hTwo,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one,mul_one]
  rw [hC, show (1/2:ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg (sq_nonneg x),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le,
    show -((1/2:ℝ)*x^2) = -x^2/2 by ring]
  field_simp [hx.ne'] <;> ring

theorem lintegral_standardGaussian_square {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, G (x^2) ∂gaussianReal 0 1) = ∫⁻ t, G t ∂gammaMeasure (1/2) (1/2) := by
  let H (x : ℝ) := gaussianPDF 0 1 x*G (x^2)
  let F (t : ℝ) := gammaPDF (1/2) (1/2) t*G t
  have hSq : Measurable (fun x : ℝ ↦ G (x^2)) := hG.comp (measurable_id.pow_const _)
  have hPDF : Measurable (gammaPDF (1/2) (1/2)) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hH : Measurable H := (measurable_gaussianPDF _ _).mul hSq
  have hF : Measurable F := hPDF.mul hG
  have hEven (x : ℝ) : H (-x) = H x := by
    unfold H
    simp only [gaussianPDF_def, gaussianPDFReal_def,sub_zero,neg_sq]
  rw [gaussianReal_of_var_ne_zero _ (by simp), gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hSq,
    lintegral_withDensity_eq_lintegral_mul _ hPDF hG]
  change (∫⁻ x, H x) = ∫⁻ t, F t
  calc
    _ = 2*(∫⁻ x in Ioi (0:ℝ), H x) := lintegral_even_volume_eq_two_Ioi hH hEven
    _ = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (2*x)*F (x^2) := by
      rw [← lintegral_const_mul _ hH]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      unfold H F
      rw [← mul_assoc, ← mul_assoc, gammaPDF_half_square_mul_jacobian (show 0 < x from hx)]
    _ = ∫⁻ t in Ioi (0:ℝ), F t := (lintegral_Ioi_of_square F).symm
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr_ae
      have hNZ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
      filter_upwards [hNZ] with t ht
      rcases lt_or_gt_of_ne ht with hn | hp
      · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt.mpr hn.le)]
        unfold F
        rw [gammaPDF_of_neg hn, zero_mul]
      · exact indicator_of_mem hp F

theorem standardGaussian_map_square_eq_gamma :
    (gaussianReal 0 1).map (fun x : ℝ ↦ x^2) = gammaMeasure (1/2) (1/2) := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hSq : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const 2
  rw [lintegral_map hG hSq]
  exact lintegral_standardGaussian_square hG

end NHBandPoisson
