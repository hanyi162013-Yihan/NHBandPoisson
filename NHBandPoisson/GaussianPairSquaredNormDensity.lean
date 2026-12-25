module

public import NHBandPoisson.GaussianPairSquaredNormConcentration
public import NHBandPoisson.ComplexMassVolume
public import NHBandPoisson.GaussianRowWeightStability

/-! Polar integration expresses the sum of two centered Gaussian
squares as a mixture of exponential densities. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def gaussianPairRadialRate (v w : ℝ≥0) (θ : ℝ) : ℝ :=
  (Real.cos θ)^2 / (2*(v:ℝ)) + (Real.sin θ)^2 / (2*(w:ℝ))

def gaussianPairRadialDensityKernel (v w : ℝ≥0) (t θ : ℝ) : ℝ :=
  (gaussianRealDensityUpperBound v * gaussianRealDensityUpperBound w / 2) *
    Real.exp (-t * gaussianPairRadialRate v w θ)

theorem continuous_gaussianPairRadialDensityKernel (v w : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianPairRadialDensityKernel v w p.1 p.2) := by
  unfold gaussianPairRadialDensityKernel gaussianPairRadialRate
  fun_prop

theorem gaussianPairRadialRate_nonneg (v w : ℝ≥0) (θ : ℝ) :
    0 ≤ gaussianPairRadialRate v w θ := by unfold gaussianPairRadialRate; positivity

theorem gaussianPairRadialDensityKernel_nonneg (v w : ℝ≥0) (t θ : ℝ) :
    0 ≤ gaussianPairRadialDensityKernel v w t θ := by
  unfold gaussianPairRadialDensityKernel gaussianRealDensityUpperBound
  positivity

private theorem gaussianPDF_polarCoord_symm_mul (v w : ℝ≥0) (r θ : ℝ) :
    gaussianPDF 0 v (polarCoord.symm (r, θ)).1 *
      gaussianPDF 0 w (polarCoord.symm (r, θ)).2 =
        ENNReal.ofReal (2 * gaussianPairRadialDensityKernel v w (r^2) θ) := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v _)]
  simp only [gaussianPDFReal_def, sub_zero]
  apply congrArg ENNReal.ofReal
  change (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(r * Real.cos θ)^2 / (2 * (v : ℝ))) *
      ((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ *
        Real.exp (-(r * Real.sin θ)^2 / (2 * (w : ℝ)))) = _
  unfold gaussianPairRadialDensityKernel gaussianRealDensityUpperBound gaussianPairRadialRate
  have he :
      -(r * Real.cos θ)^2 / (2 * (v : ℝ)) + -(r * Real.sin θ)^2 / (2 * (w : ℝ)) =
        -r^2 * ((Real.cos θ)^2 / (2*(v:ℝ)) + (Real.sin θ)^2 / (2*(w:ℝ))) := by ring
  rw [← he, Real.exp_add]
  ring

set_option maxHeartbeats 2000000 in
theorem lintegral_gaussianReal_prod_squaredNorm
    {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p : ℝ × ℝ, G (p.1^2+p.2^2) ∂(gaussianReal 0 v).prod (gaussianReal 0 w)) =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (gaussianPairRadialDensityKernel v w t θ) * G t := by
  let K (p : ℝ × ℝ) := ENNReal.ofReal (gaussianPairRadialDensityKernel v w p.1 p.2) * G p.1
  let J (p : ℝ × ℝ) := ENNReal.ofReal (2*p.1) * K (p.1^2,p.2)
  let D (p : ℝ × ℝ) := gaussianPDF 0 v p.1 * gaussianPDF 0 w p.2 * G (p.1^2+p.2^2)
  have hPDF : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF 0 v p.1 * gaussianPDF 0 w p.2) :=
    ((measurable_gaussianPDF 0 v).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 w).comp measurable_snd)
  have hObs : Measurable (fun p : ℝ × ℝ ↦ G (p.1^2+p.2^2)) := hG.comp (by fun_prop)
  have hK : Measurable K :=
    (continuous_gaussianPairRadialDensityKernel v w).measurable.ennreal_ofReal.mul (hG.comp measurable_fst)
  have hJ : Measurable J := ((measurable_fst.const_mul 2).ennreal_ofReal).mul
    (hK.comp (measurable_fst.pow_const 2 |>.prodMk measurable_snd))
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hw,
    MeasureTheory.prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ hPDF hObs]
  change (∫⁻ p, D p) = _
  rw [← lintegral_comp_polarCoord_symm D]
  calc
    _ = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, J p := by
      apply lintegral_congr
      rintro ⟨r,θ⟩
      have he : (polarCoord.symm (r, θ)).1^2 + (polarCoord.symm (r, θ)).2^2 = r^2 := by
        change (r*Real.cos θ)^2 + (r*Real.sin θ)^2 = r^2
        calc
          _ = r^2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
      simp only [smul_eq_mul, D, J, K, he, gaussianPDF_polarCoord_symm_mul,
        ENNReal.ofReal_mul (show 0 ≤ (2:ℝ) by norm_num)]
      ac_rfl
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0:ℝ), J (r,θ) :=
      setLIntegral_prod_symm _ hJ.aemeasurable
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioi (0:ℝ), K (t,θ) := by
      apply lintegral_congr
      intro θ
      exact (lintegral_Ioi_of_square (fun t ↦ K (t,θ))).symm
    _ = _ := by
      rw [← setLIntegral_prod_symm _ hK.aemeasurable, setLIntegral_prod _ hK.aemeasurable]

def gaussianPairRadialRateBound (v w : ℝ≥0) : ℝ :=
  (2*(v:ℝ))⁻¹ + (2*(w:ℝ))⁻¹

theorem gaussianPairRadialRate_le (v w : ℝ≥0) (θ : ℝ) :
    gaussianPairRadialRate v w θ ≤ gaussianPairRadialRateBound v w := by
  have hC : Real.cos θ ^ 2 ≤ 1 := by linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hS : Real.sin θ ^ 2 ≤ 1 := by linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  unfold gaussianPairRadialRate gaussianPairRadialRateBound
  simp only [div_eq_mul_inv]
  exact add_le_add ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (one_mul _))

def gaussianPairSquaredNormDensity (v w : ℝ≥0) : ℝ → ℝ :=
  (Ici (0:ℝ)).indicator
    (fun t ↦ ∫ θ in Ioo (-Real.pi) Real.pi, gaussianPairRadialDensityKernel v w t θ)

theorem measurable_gaussianPairSquaredNormDensity (v w : ℝ≥0) :
    Measurable (gaussianPairSquaredNormDensity v w) :=
  (continuous_gaussianPairRadialDensityKernel v w).stronglyMeasurable.integral_prod_right'.measurable.indicator
    measurableSet_Ici

private theorem integrableOn_gaussianPairRadialDensityKernel (v w : ℝ≥0) (t : ℝ) :
    IntegrableOn (gaussianPairRadialDensityKernel v w t) (Ioo (-Real.pi) Real.pi) := by
  let C := gaussianRealDensityUpperBound v * gaussianRealDensityUpperBound w / 2
  have hc : 0 ≤ C := by unfold C gaussianRealDensityUpperBound; positivity
  refine Integrable.of_bound
    ((continuous_gaussianPairRadialDensityKernel v w).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (C * Real.exp (|t| * gaussianPairRadialRateBound v w)) (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianPairRadialDensityKernel_nonneg v w t θ)]
  change C * Real.exp (-t * gaussianPairRadialRate v w θ) ≤ _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  exact (mul_le_mul_of_nonneg_right (neg_le_abs t) (gaussianPairRadialRate_nonneg v w θ)).trans
    (mul_le_mul_of_nonneg_left (gaussianPairRadialRate_le v w θ) (abs_nonneg _))

private theorem volumeReal_gaussianPairAngleInterval :
    volume.real (Ioo (-Real.pi) Real.pi) = 2*Real.pi := by
  rw [measureReal_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity)]

theorem gaussianPairSquaredNormDensity_mem_Icc (v w : ℝ≥0) (t : ℝ) :
    gaussianPairSquaredNormDensity v w t ∈ Icc 0 (gaussianPairSquaredNormDensityBound v w) := by
  let C := gaussianRealDensityUpperBound v * gaussianRealDensityUpperBound w / 2
  have hc : 0 ≤ C := by unfold C gaussianRealDensityUpperBound; positivity
  by_cases ht : t ∈ Ici (0:ℝ)
  · rw [gaussianPairSquaredNormDensity, indicator_of_mem ht]
    refine ⟨integral_nonneg (gaussianPairRadialDensityKernel_nonneg v w t), ?_⟩
    calc
      _ ≤ ∫ _θ in Ioo (-Real.pi) Real.pi, C :=
        integral_mono (integrableOn_gaussianPairRadialDensityKernel v w t)
          (integrable_const C) fun θ ↦ by
            change C * Real.exp (-t * gaussianPairRadialRate v w θ) ≤ C
            refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) hc).trans_eq (mul_one _)
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (gaussianPairRadialRate_nonneg v w θ)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, volumeReal_gaussianPairAngleInterval]
        unfold C gaussianPairSquaredNormDensityBound
        ring
  · rw [gaussianPairSquaredNormDensity, indicator_of_notMem ht]
    exact ⟨le_rfl, by unfold gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound; positivity⟩

theorem gaussianReal_prod_map_squaredNorm_eq_withDensity {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map (fun p : ℝ × ℝ ↦ p.1^2 + p.2^2) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPairSquaredNormDensity v w t)) := by
  ext S hS
  let G : ℝ → ℝ≥0∞ := S.indicator 1
  have hG : Measurable G := measurable_const.indicator hS
  have hF : Measurable (fun p : ℝ × ℝ ↦ p.1^2 + p.2^2) := by fun_prop
  have hM : Measurable (fun t : ℝ ↦ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (gaussianPairRadialDensityKernel v w t θ) * G t) :=
    ((continuous_gaussianPairRadialDensityKernel v w).measurable.ennreal_ofReal.mul
      (hG.comp measurable_fst)).lintegral_prod_right'
  rw [← lintegral_indicator_one hS, lintegral_map hG hF,
    lintegral_gaussianReal_prod_squaredNorm hv hw hG, withDensity_apply _ hS,
    ← lintegral_indicator hS, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hNZ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hNZ] with t ht₀
  by_cases ht : t ∈ Ioi (0:ℝ)
  · have hK : Measurable (fun θ ↦ ENNReal.ofReal (gaussianPairRadialDensityKernel v w t θ)) :=
      ((continuous_gaussianPairRadialDensityKernel v w).measurable.comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [indicator_of_mem ht, lintegral_mul_const _ hK,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_gaussianPairRadialDensityKernel v w t)
        (ae_of_all _ (gaussianPairRadialDensityKernel_nonneg v w t))]
    have ht' : t ∈ Ici (0:ℝ) := (show 0 < t from ht).le
    by_cases hs : t ∈ S <;> simp [G, gaussianPairSquaredNormDensity, indicator_of_mem ht', hs]
  · rw [indicator_of_notMem ht]
    have ht' : t ∉ Ici (0:ℝ) := fun h ↦ ht (lt_of_le_of_ne h ht₀.symm)
    by_cases hs : t ∈ S <;> simp [gaussianPairSquaredNormDensity, indicator_of_notMem ht', hs]

theorem abs_gaussianPairSquaredNormDensity_sub_le {v w : ℝ≥0} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |gaussianPairSquaredNormDensity v w s - gaussianPairSquaredNormDensity v w t| ≤
      gaussianPairSquaredNormDensityBound v w * gaussianPairRadialRateBound v w * |s-t| := by
  let C := gaussianRealDensityUpperBound v * gaussianRealDensityUpperBound w / 2
  have hc : 0 ≤ C := by unfold C gaussianRealDensityUpperBound; positivity
  have hi (u : ℝ) := integrableOn_gaussianPairRadialDensityKernel v w u
  rw [gaussianPairSquaredNormDensity, indicator_of_mem (show s ∈ Ici (0:ℝ) from hs),
    indicator_of_mem (show t ∈ Ici (0:ℝ) from ht), ← integral_sub (hi s) (hi t)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _θ in Ioo (-Real.pi) Real.pi, C * (gaussianPairRadialRateBound v w * |s-t|) := by
      refine integral_mono ((hi s).sub (hi t)).abs (integrable_const _) fun θ ↦ ?_
      let q := gaussianPairRadialRate v w θ
      have hq : 0 ≤ q := gaussianPairRadialRate_nonneg v w θ
      change |C * Real.exp (-s*q) - C * Real.exp (-t*q)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      refine (abs_exp_sub_exp_le_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hq)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hq)).trans ?_
      rw [show -s*q - -t*q = -(s-t)*q by ring, abs_mul, abs_neg, abs_of_nonneg hq,
        mul_comm (gaussianPairRadialRateBound v w)]
      exact mul_le_mul_of_nonneg_left (gaussianPairRadialRate_le v w θ) (abs_nonneg _)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, volumeReal_gaussianPairAngleInterval]
      unfold C gaussianPairSquaredNormDensityBound
      ring

end NHBandPoisson
