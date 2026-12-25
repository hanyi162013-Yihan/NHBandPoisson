module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Two elementary integrations give Mills bounds for the
Gaussian tail integral and identify its exact leading constant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem gaussianTailIntegral_mills_bounds {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    let T := r*Real.exp (b*r^2)*(∫ x in Ioi r, Real.exp (-b*x^2))
    (2*b+(r^2)⁻¹)⁻¹ ≤ T ∧ T ≤ (2*b)⁻¹ := by
  intro T
  let G (x : ℝ) := Real.exp (-b*x^2)
  let H := ∫ x in Ioi r, G x
  have hb₂ : 0 < 2*b := by positivity
  have hG (x : ℝ) : 0 < G x := Real.exp_pos _
  have hI : IntegrableOn G (Ioi r) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hD (x : ℝ) : HasDerivAt G ((-2*b*x)*G x) x := by
    have h : HasDerivAt (fun y : ℝ ↦ -b*y^2) (-2*b*x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul (-b) using 1 <;> simp [id_eq] <;> ring
    convert (Real.hasDerivAt_exp (-b*x^2)).comp x h using 1 <;>
      simp [G,Function.comp_def,neg_mul] <;> ring
  have hPow : Tendsto (fun x : ℝ ↦ x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hInfinity : Tendsto G atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hPow.const_mul_atTop hb))
    exact h.congr fun x ↦ by simp only [Function.comp_apply,G,neg_mul]
  have hDUpper (x : ℝ) : HasDerivAt (fun y ↦ -(G y)) (2*b*x*G x) x := by
    convert (hD x).neg using 1
    ring
  have hIU : IntegrableOn (fun x : ℝ ↦ 2*b*x*G x) (Ioi r) := by
    simpa only [G,mul_assoc] using ((integrable_mul_exp_neg_mul_sq hb).const_mul (2*b)).integrableOn
  have hUpper : (∫ x in Ioi r, 2*b*x*G x) = G r := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x (_ : x ∈ Ici r) ↦ hDUpper x) hIU hInfinity.neg
    simpa only [neg_zero,sub_neg_eq_add,zero_add] using h
  have hU : 2*b*r*H ≤ G r := by
    rw [← hUpper,← integral_const_mul]
    apply integral_mono_ae (hI.const_mul _) hIU
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show r < x from hx).le hb₂.le) (hG x).le
  let F (x : ℝ) := (2*b+(x^2)⁻¹)*G x
  let K := 2*b+(r^2)⁻¹
  have hK : 0 < K := add_pos_of_pos_of_nonneg hb₂ (by positivity)
  have hDLower (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y ↦ -(G y)/y) (F x) x := by
    convert (hDUpper x).div (hasDerivAt_id x) hx.ne' using 1 <;>
      first | rfl | (change (2*b+(x^2)⁻¹)*G x = _; simp only [id_eq]; field_simp [hx.ne']; ring)
  have hFB (x : ℝ) (hx : r < x) : 0 ≤ F x ∧ F x ≤ K*G x := by
    have hx₀ := hr.trans hx
    have hSq : r^2 ≤ x^2 := (sq_le_sq₀ hr.le hx₀.le).mpr hx.le
    have hInv : (x^2)⁻¹ ≤ (r^2)⁻¹ := inv_le_inv₀ (pow_pos hx₀ 2) (pow_pos hr 2) |>.mpr hSq
    exact ⟨by unfold F; positivity,
      mul_le_mul_of_nonneg_right (add_le_add_right hInv _) (hG x).le⟩
  have hIL : IntegrableOn F (Ioi r) := by
    apply (hI.const_mul K).mono' (by unfold F G; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨h₀,hB⟩ := hFB x hx
    rwa [Real.norm_of_nonneg h₀]
  have hLower : (∫ x in Ioi r, F x) = G r/r := by
    have hInf : Tendsto (fun x ↦ -(G x)/x) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,neg_zero,zero_mul] using hInfinity.neg.mul tendsto_inv_atTop_zero
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x (hx : x ∈ Ici r) ↦ hDLower x (hr.trans_le hx)) hIL hInf
    simpa only [zero_sub,neg_div,neg_neg] using h
  have hL : G r/r ≤ K*H := by
    rw [← hLower,← integral_const_mul]
    exact integral_mono_ae hIL (hI.const_mul K)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ (hFB x hx).2)
  have hGR : G r*Real.exp (b*r^2) = 1 := by
    unfold G
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have hR : 0 < r*Real.exp (b*r^2) := mul_pos hr (Real.exp_pos _)
  have hT : T = r*Real.exp (b*r^2)*H := rfl
  constructor
  · change K⁻¹ ≤ T
    rw [inv_eq_one_div,div_le_iff₀ hK,hT]
    calc
      1 = (G r/r)*(r*Real.exp (b*r^2)) := by
        rw [← mul_assoc,div_mul_cancel₀ _ hr.ne',hGR]
      _ ≤ (K*H)*(r*Real.exp (b*r^2)) := mul_le_mul_of_nonneg_right hL hR.le
      _ = _ := by ring
  · rw [inv_eq_one_div,le_div_iff₀ hb₂,hT]
    calc
      _ = (2*b*r*H)*Real.exp (b*r^2) := by ring
      _ ≤ G r*Real.exp (b*r^2) := mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le
      _ = 1 := hGR

theorem tendsto_gaussianTailIntegral_mills {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℝ ↦ r*Real.exp (b*r^2)*(∫ x in Ioi r, Real.exp (-b*x^2)))
      atTop (𝓝 ((2*b)⁻¹)) := by
  have hb₂ : 0 < 2*b := by positivity
  have hSq : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hInv : Tendsto (fun r : ℝ ↦ (r^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hSq
  have hLow : Tendsto (fun r : ℝ ↦ (2*b+(r^2)⁻¹)⁻¹) atTop (𝓝 ((2*b)⁻¹)) := by
    have h := hInv.const_add (2*b)
    rw [add_zero] at h
    exact h.inv₀ hb₂.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (gaussianTailIntegral_mills_bounds hb hr).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (gaussianTailIntegral_mills_bounds hb hr).2

end NHBandPoisson
