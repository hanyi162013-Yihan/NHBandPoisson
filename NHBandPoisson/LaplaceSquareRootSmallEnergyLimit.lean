module

public import NHBandPoisson.LaplaceSquareRootTiltConcentration
public import Mathlib.Analysis.Real.Sqrt

/-! A square-root log-Laplace limit determines the exact logarithmic
small-value probability for a nonnegative law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem measureReal_Iic_pos_of_log_probabilityLaplace_sq_div_atTop {P : ProbabilityMeasure ℝ}
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c)))
    {x : ℝ} (hx : 0 < x) :
    0 < (P : Measure ℝ).real (Iic x) := by
  have hL := eventually_measureReal_Iic_ge_exp_mul_probabilityLaplace hP h
    (a:=c/4) (b:=c) (by positivity) (by linarith) (by linarith)
  obtain ⟨s,⟨hsL,hsB⟩,hs⟩ := ((hL.and (eventually_ge_atTop (c/x))).and
    (eventually_gt_atTop (0:ℝ))).exists
  have he : c/s ≤ x := (div_le_iff₀ hs).mpr (by
    have := (div_le_iff₀ hx).mp hsB
    simpa only [mul_comm s x] using this)
  have hpos := div_pos (mul_pos (Real.exp_pos (c/4*s))
    (realProbabilityLaplace_pos P hP (sq_nonneg s))) (by norm_num : (0:ℝ) < 2)
  exact hpos.trans_le (hsL.trans (measureReal_mono (Iic_subset_Iic.mpr he)))

set_option maxHeartbeats 4600000 in
theorem tendsto_inv_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop
    {P : ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c))) :
    Tendsto (fun s : ℝ ↦ Real.log ((P : Measure ℝ).real (Iic s⁻¹))/s) atTop (𝓝 (-(c^2)/4)) := by
  let L := realProbabilityLaplace P
  let F (x : ℝ) := (P : Measure ℝ).real (Iic x)
  let k := c/2
  have hk : 0 < k := half_pos hc
  have hPos {x : ℝ} (hx : 0 < x) : 0 < F x :=
    measureReal_Iic_pos_of_log_probabilityLaplace_sq_div_atTop hP hc h hx
  have hUpper : ∀ᶠ s : ℝ in atTop,
      Real.log (F s⁻¹)/s ≤ k^2+Real.log (L ((k*s)^2))/s := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hI := measureReal_Iic_le_exp_mul_probabilityLaplace P hP (sq_nonneg (k*s)) s⁻¹
    have hArg : (k*s)^2*s⁻¹ = k^2*s := by field_simp [hs.ne']
    rw [hArg] at hI
    have hLog := Real.log_le_log (hPos (inv_pos.mpr hs)) hI
    rw [Real.log_mul (Real.exp_pos _).ne' (realProbabilityLaplace_pos P hP (sq_nonneg (k*s))).ne',
      Real.log_exp] at hLog
    have hh := div_le_div_of_nonneg_right hLog hs.le
    rw [add_div,mul_div_cancel_right₀ _ hs.ne'] at hh
    exact hh
  have hUpperLim : Tendsto (fun s : ℝ ↦ k^2+Real.log (L ((k*s)^2))/s) atTop (𝓝 (-(c^2)/4)) := by
    have h' := (tendsto_log_probabilityLaplace_sq_rescaled_div_atTop h hk).const_add (k^2)
    have he : k^2+-c*k = -(c^2)/4 := by unfold k; ring
    rw [he] at h'
    exact h'
  have hLower {a b : ℝ} (ha : 0 < a) (ha' : a < c/2) (hb : c/2 < b) :
      ∀ᶠ s : ℝ in atTop, a*b+Real.log (L ((b*s)^2))/s-Real.log 2/s ≤ Real.log (F s⁻¹)/s := by
    have hb₀ : 0 < b := hk.trans hb
    have hAt : Tendsto (fun s : ℝ ↦ b*s) atTop atTop := tendsto_id.const_mul_atTop hb₀
    have hL := hAt.eventually (eventually_measureReal_Iic_ge_exp_mul_probabilityLaplace hP h ha ha' hb)
    filter_upwards [hL,eventually_gt_atTop (0:ℝ)] with s hL hs
    change Real.exp (a*(b*s))*L ((b*s)^2)/2 ≤ F (b/(b*s)) at hL
    have he : b/(b*s) = s⁻¹ := by field_simp [hb₀.ne',hs.ne']
    rw [he] at hL
    have hE := Real.exp_pos (a*(b*s))
    have hL₀ := realProbabilityLaplace_pos P hP (sq_nonneg (b*s))
    have hh := Real.log_le_log (div_pos (mul_pos hE hL₀) (by norm_num : (0:ℝ) < 2)) hL
    rw [Real.log_div (mul_pos hE hL₀).ne' (by norm_num),Real.log_mul hE.ne' hL₀.ne',Real.log_exp] at hh
    have hh' := div_le_div_of_nonneg_right hh hs.le
    rw [sub_div,add_div,← mul_assoc,mul_div_cancel_right₀ _ hs.ne'] at hh'
    exact hh'
  have hLowerLim (a : ℝ) {b : ℝ} (hb : 0 < b) :
      Tendsto (fun s : ℝ ↦ a*b+Real.log (L ((b*s)^2))/s-Real.log 2/s) atTop (𝓝 (b*(a-c))) := by
    have h₁ := (tendsto_log_probabilityLaplace_sq_rescaled_div_atTop h hb).const_add (a*b)
    have h₂ : Tendsto (fun s : ℝ ↦ Real.log 2/s) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log 2)
    have h' := h₁.sub h₂
    have he : a*b+-c*b-0 = b*(a-c) := by ring
    rw [he] at h'
    exact h'
  apply tendsto_order.mpr
  constructor
  · intro w hw
    have hw' : w < -(k^2) := hw.trans_eq (by unfold k; ring)
    let v := Real.sqrt (-w)
    have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
    have hv₂ : v^2 = -w := Real.sq_sqrt (by linarith [sq_nonneg k])
    have hv : k < v := by
      by_contra! hbad
      have hh := pow_le_pow_left₀ hv₀ hbad 2
      linarith [hv₂]
    let b := min ((k+v)/2) (3*c/4)
    let a := c-b
    have hb : k < b := lt_min (by linarith) (by unfold k; linarith)
    have hbc : b < c := (min_le_right _ _).trans_lt (by linarith)
    have hbv : b < v := (min_le_left _ _).trans_lt (by linarith)
    have ha : 0 < a := sub_pos.mpr hbc
    have ha' : a < c/2 := by unfold a k at *; linarith
    have hb₀ : 0 < b := hk.trans hb
    have hw'' : w < b*(a-c) := by
      have hd := mul_pos (sub_pos.mpr hbv) (add_pos_of_nonneg_of_pos hv₀ hb₀)
      unfold a
      nlinarith only [hv₂,hd]
    filter_upwards [(hLowerLim a hb₀).eventually (lt_mem_nhds hw''),hLower ha ha' hb] with s hs hS
    exact hs.trans_le hS
  · intro w hw
    filter_upwards [hUpperLim.eventually (gt_mem_nhds hw),hUpper] with s hs hS
    exact hS.trans_lt hs

theorem tendsto_mul_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop
    {P : ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c))) :
    Tendsto (fun x : ℝ ↦ x*Real.log ((P : Measure ℝ).real (Iic x))) (𝓝[>] 0) (𝓝 (-(c^2)/4)) := by
  have h' := (tendsto_inv_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop hP hc h).comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)
  exact h'.congr fun x ↦ by
    change Real.log ((P : Measure ℝ).real (Iic (x⁻¹)⁻¹))/x⁻¹ = _
    rw [inv_inv,div_inv_eq_mul,mul_comm]

end NHBandPoisson
