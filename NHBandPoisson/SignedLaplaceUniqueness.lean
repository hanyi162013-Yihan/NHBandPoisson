module

public import NHBandPoisson.NonnegativeLaplaceUniqueness
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A continuous integrable function supported on nonnegative reals
is determined by its Laplace integrals at positive arguments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem integrable_exp_neg_mul_of_integrable_nonnegative_support
    {f : ℝ → ℝ} (hf : Integrable f) (hM : Measurable f)
    (h₀ : ∀ x < (0:ℝ), f x = 0) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x ↦ Real.exp (-u*x)*f x) := by
  refine hf.norm.mono' ((Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).mul hM).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rcases le_or_gt (0:ℝ) x with hx | hx
  · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg (f x))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hx))
  · rw [h₀ x hx,mul_zero,norm_zero]

private theorem ae_nonnegative_withDensity_of_zero_below
    {f : ℝ → ℝ} (h₀ : ∀ x < (0:ℝ), f x = 0) :
    ∀ᵐ x ∂volume.withDensity (fun y ↦ ENNReal.ofReal (f y)), 0 ≤ x := by
  let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have he : μ (Iio 0) = 0 := by
    unfold μ
    rw [withDensity_apply _ measurableSet_Iio]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with x hx
    rw [h₀ x hx,ENNReal.ofReal_zero]
  simpa only [mem_Iio,not_lt] using (measure_eq_zero_iff_ae_notMem.mp he)

set_option maxHeartbeats 3300000 in
theorem eq_zero_of_continuous_integrable_laplace_eq_zero
    {f : ℝ → ℝ} (hf : Integrable f) (hC : Continuous f) (h₀ : ∀ x < (0:ℝ), f x = 0)
    (h : ∀ u > (0:ℝ), (∫ x, Real.exp (-u*x)*f x) = 0) : f = 0 := by
  let a (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hA : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hz : (∫ x, f x) = 0 := by
    have ht := tendsto_integral_of_dominated_convergence (f:=f) (fun x ↦ ‖f x‖)
      (fun n ↦ (integrable_exp_neg_mul_of_integrable_nonnegative_support hf hC.measurable h₀ (ha n).le).aestronglyMeasurable)
      hf.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · simp_rw [h (a _) (ha _)] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · rcases le_or_gt (0:ℝ) x with hx | hx
      · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha n).le) hx))
      · rw [h₀ x hx,mul_zero,norm_zero]
    · have he := Real.continuous_exp.continuousAt.tendsto.comp (hA.neg.mul_const x)
      have hT := he.mul (tendsto_const_nhds (x:=f x))
      simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,Function.comp_apply] using hT
  let F (x : ℝ) := max (f x) 0
  let G (x : ℝ) := max (-f x) 0
  have hFM : Measurable F := hC.measurable.max measurable_const
  have hGM : Measurable G := hC.measurable.neg.max measurable_const
  have hp (x : ℝ) : 0 ≤ F x := le_max_right _ _
  have hq (x : ℝ) : 0 ≤ G x := le_max_right _ _
  have hFI : Integrable F := hf.norm.mono' hFM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hp x)]
    exact max_le (le_abs_self _) (abs_nonneg _))
  have hGI : Integrable G := hf.norm.mono' hGM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hq x)]
    exact max_le (neg_le_abs _) (abs_nonneg _))
  have he (x : ℝ) : f x = F x-G x := by
    unfold F G
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have hF₀ (x : ℝ) (hx : x < 0) : F x = 0 := by simp [F,h₀ x hx]
  have hG₀ (x : ℝ) (hx : x < 0) : G x = 0 := by simp [G,h₀ x hx]
  let P := volume.withDensity (fun x ↦ ENNReal.ofReal (F x))
  let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (G x))
  haveI : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hFI.hasFiniteIntegral
  haveI : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hGI.hasFiniteIntegral
  have hPQ : P = Q := by
    refine measure_eq_of_nonnegative_laplace (ae_nonnegative_withDensity_of_zero_below hF₀)
      (ae_nonnegative_withDensity_of_zero_below hG₀) fun u hu ↦ ?_
    have hU : (∫ x, Real.exp (-u*x)*f x) = 0 := by
      rcases lt_or_eq_of_le hu with hU | rfl
      · exact h u hU
      · simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul] using hz
    have hExpP := integrable_exp_neg_mul_of_integrable_nonnegative_support hFI hFM hF₀ hu
    have hExpQ := integrable_exp_neg_mul_of_integrable_nonnegative_support hGI hGM hG₀ hu
    have hDiff : (∫ x, Real.exp (-u*x)*F x)-(∫ x, Real.exp (-u*x)*G x) = 0 := by
      rw [← integral_sub hExpP hExpQ]
      simpa only [← mul_sub,← he] using hU
    unfold P Q
    rw [integral_withDensity_eq_integral_toReal_smul hFM.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hGM.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hp _),ENNReal.toReal_ofReal (hq _),smul_eq_mul]
    simpa only [mul_comm] using sub_eq_zero.mp hDiff
  have hAE : F =ᵐ[volume] G := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq F G hFI hGI
    intro S hS _
    have h := congrArg ENNReal.toReal (congrArg (fun μ : Measure ℝ ↦ μ S) hPQ)
    unfold P Q at h
    rw [withDensity_apply _ hS,withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hFI.integrableOn (ae_of_all _ hp),
      ← ofReal_integral_eq_lintegral_ofReal hGI.integrableOn (ae_of_all _ hq),
      ENNReal.toReal_ofReal (integral_nonneg hp),ENNReal.toReal_ofReal (integral_nonneg hq)] at h
    exact h
  have hf₀ : f =ᵐ[volume] 0 := hAE.mono fun x hx ↦ by rw [he x,hx,sub_self]; rfl
  exact (Continuous.ae_eq_iff_eq volume hC continuous_const).mp hf₀

end NHBandPoisson
