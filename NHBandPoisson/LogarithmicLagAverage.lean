module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A one-sided slope gives the coefficient of the logarithmic
divergence of its inverse-square lag integral. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_div_sq_over_log_of_slope
    {D : ℝ → ℝ} (hD : Continuous D) {c : ℝ}
    (hSlope : Tendsto (fun t : ℝ ↦ D t/t) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (∫ t in ((N:ℝ)⁻¹)..1, D t/t^2)/Real.log (N:ℝ)) atTop (𝓝 c) := by
  let G (t : ℝ) := D t/t^2
  let E (t : ℝ) := G t-c*t⁻¹
  let r (N : ℕ) := (N:ℝ)⁻¹
  let L (N : ℕ) := Real.log (N:ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hG : ContinuousOn G (Ioi 0) := hD.continuousOn.div (continuous_id.pow 2).continuousOn
    (fun t ht ↦ (sq_pos_of_pos ht).ne')
  have hInv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioi 0) :=
    continuous_id.continuousOn.inv₀ (fun t ht ↦ (show 0<t from ht).ne')
  have hE : ContinuousOn E (Ioi 0) := hG.sub (hInv.const_mul c)
  have hIn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {F : ℝ → ℝ}
      (hF : ContinuousOn F (Ioi 0)) : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hF.mono (fun _ ht ↦ ha.trans_le ht.1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hSmall : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |D x/x-c| < ε/2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hSlope) (ε/2) hε'
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hSmall)
  let δ := min 1 (d/2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith)
  have hLocal (x : ℝ) (hx : 0 < x) (hx' : x ≤ δ) : |D x/x-c| < ε/2 := by
    apply hBall _ hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
    exact hx'.trans_lt hδd
  let S := ∫ t in δ..1, E t
  have hS : Tendsto (fun N : ℕ ↦ |S|/L N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hL).const_mul |S|
  filter_upwards [eventually_gt_atTop (0:ℕ),hr.eventually (Iio_mem_nhds hδ),
    hL.eventually (eventually_gt_atTop (0:ℝ)),hS.eventually (Iio_mem_nhds hε')]
    with N hN hNδ hLn hTail
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hR : 0 < r N := inv_pos.mpr hn
  have hRδ : r N ≤ δ := hNδ.le
  have hR₁ : r N ≤ 1 := hRδ.trans hδ'
  have hLog (b : ℝ) (hb : 0 < b) : (∫ t in r N..b, t⁻¹) = Real.log b+L N := by
    rw [integral_inv_of_pos hR hb,Real.log_div hb.ne' hR.ne']
    dsimp [r,L]
    rw [Real.log_inv,sub_neg_eq_add]
  have hAbs (t : ℝ) (ht : 0 < t) (ht' : t ≤ δ) : |E t| ≤ (ε/2)*t⁻¹ := by
    have he : E t = (D t/t-c)*t⁻¹ := by
      unfold E G
      field_simp [ht.ne']
    rw [he,abs_mul,abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_right (hLocal t ht ht').le (inv_nonneg.mpr ht.le)
  have hLoc : |∫ t in r N..δ, E t| ≤ (ε/2)*L N := by
    calc
      _ ≤ ∫ t in r N..δ, |E t| := intervalIntegral.abs_integral_le_integral_abs hRδ
      _ ≤ ∫ t in r N..δ, (ε/2)*t⁻¹ := by
        apply intervalIntegral.integral_mono_on hRδ (hIn hR hRδ hE.abs)
          ((hIn hR hRδ hInv).const_mul _)
        intro t ht
        exact hAbs t (hR.trans_le ht.1) ht.2
      _ = (ε/2)*(Real.log δ+L N) := by rw [intervalIntegral.integral_const_mul,hLog δ hδ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.log_nonpos hδ.le hδ']) hε'.le
  have hDiff : (∫ t in r N..1, G t)-c*L N = (∫ t in r N..δ, E t)+S := by
    unfold S
    rw [intervalIntegral.integral_add_adjacent_intervals (hIn hR hRδ hE) (hIn hδ hδ' hE)]
    unfold E
    rw [intervalIntegral.integral_sub (hIn hR hR₁ hG) ((hIn hR hR₁ hInv).const_mul _),
      intervalIntegral.integral_const_mul,hLog 1 zero_lt_one,Real.log_one,zero_add]
  change dist ((∫ t in r N..1, G t)/L N) c < ε
  rw [Real.dist_eq,show (∫ t in r N..1, G t)/L N-c = ((∫ t in r N..1, G t)-c*L N)/L N by
    field_simp [(show 0 < L N from hLn).ne'],abs_div,abs_of_pos hLn,hDiff]
  apply (div_lt_iff₀ hLn).mpr
  have hTail' := (div_lt_iff₀ hLn).mp hTail
  exact (abs_add_le _ _).trans_lt (by linarith only [hLoc,hTail'])

end NHBandPoisson
