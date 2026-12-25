module

public import NHBandPoisson.CrossoverWishartTraceLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-! The centered radial linear factor has an exact finite-ring
exponential moment and the Gaussian exponential-moment limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem abs_neg_log_one_sub_sub_half_sq_le {u : ℝ} (hu : |u|≤1/2) :
    |-Real.log (1-u)-u-u^2/2|≤2*|u|^3 := by
  let f (s : ℝ) := -Real.log (1-s*u)-s*u-(s*u)^2/2
  let g (s : ℝ) := u*((s*u)^2/(1-s*u))
  have hBound (s : ℝ) (hs : s∈Set.Icc 0 1) : |s*u|≤|u| := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  have hPos (s : ℝ) (hs : s∈Set.Icc 0 1) : (1:ℝ)/2≤1-s*u := by
    linarith only [(le_abs_self (s*u)).trans ((hBound s hs).trans hu)]
  have hDeriv (s : ℝ) (hs : s∈Set.Icc 0 1) : HasDerivWithinAt f (g s) (Set.Icc 0 1) s := by
    have hLin : HasDerivAt (fun s : ℝ ↦ s*u) u s := by
      simpa only [id,one_mul] using (hasDerivAt_id s).mul_const u
    have h := ((Real.hasDerivAt_log (by linarith only [hPos s hs] : 1-s*u≠0)).comp
      s ((hasDerivAt_const s 1).sub hLin)).neg.sub hLin |>.sub ((hLin.pow 2).div_const 2)
    apply (h.congr_deriv ?_).hasDerivWithinAt
    unfold g
    field_simp [show 1-s*u≠0 by linarith only [hPos s hs]]
    ring
  have hDerivBound (s : ℝ) (hs : s∈Set.Icc 0 1) : ‖g s‖≤2*|u|^3 := by
    have hs' : 0<1-s*u := by linarith only [hPos s hs]
    have hSq : (s*u)^2≤|u|^2 := by
      rw [← sq_abs (s*u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound s hs) _
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (s*u)),abs_of_pos hs']
    have h : (s*u)^2/(1-s*u)≤2*|u|^2 := by
      apply (div_le_iff₀ hs').mpr
      calc
        _ ≤ |u|^2 := hSq
        _ ≤ _ := by
          have hp := mul_nonneg (sq_nonneg (|u|)) (sub_nonneg.mpr (hPos s hs))
          nlinarith only [hp]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hDeriv (fun s hs ↦ hDerivBound s ⟨hs.1,hs.2.le⟩)
  simpa [f, Real.norm_eq_abs] using h

set_option maxHeartbeats 4300000 in
theorem tendsto_toReal_lintegral_exp_ginibreWishartFieldCenteredTrace {k : ℕ} (hk : 0<k)
    (L W : ℕ→ℕ) (hW : Tendsto W atTop atTop)
    {τ a₀ : ℝ} (hAspect : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℝ) (ha : Tendsto a atTop (𝓝 a₀)) :
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ ginibreScaledWishartLaw (W n) (W n) k)
    Tendsto (fun n ↦ (∫⁻ R,ENNReal.ofReal (Real.exp (a n*ginibreWishartFieldCenteredTrace R))
      ∂μ n).toReal) atTop (𝓝 (Real.exp (τ*k*a₀^2/2))) := by
  intro μ
  let w (n : ℕ) : ℝ := W n
  let u (n : ℕ) : ℝ := a n/w n
  let F (n : ℕ) : ℝ := (L n:ℝ)*k*w n*(-Real.log (1-u n)-u n)
  let P (n : ℕ) : ℝ := (L n:ℝ)/w n*k*(a n)^2/2
  let Q (n : ℕ) : ℝ := ((L n:ℝ)/w n)*(2*k*|a n|^3)*(w n)⁻¹
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hi : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hw
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,div_eq_mul_inv,mul_zero] using ha.mul hi
  have hP : Tendsto P atTop (𝓝 (τ*k*a₀^2/2)) :=
    ((hAspect.mul_const (k:ℝ)).mul (ha.pow 2)).div_const 2
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q,mul_zero] using (hAspect.mul ((ha.abs.pow 3).const_mul (2*k:ℝ))).mul hi
  have hU : ∀ᶠ n in atTop, |u n|≤1/2 := by
    have h : Tendsto (fun n ↦ |u n|) atTop (𝓝 0) := by simpa only [abs_zero] using hu.abs
    exact h.eventually_le_const (by norm_num)
  have hErr : Tendsto (fun n ↦ |F n-P n|) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hQ
    filter_upwards [hU, hw.eventually_gt_atTop 0] with n hn hWn
    have hV : F n-P n=(L n:ℝ)*k*w n*(-Real.log (1-u n)-u n-(u n)^2/2) := by
      unfold F P u
      field_simp [hWn.ne']
    rw [hV,abs_mul,abs_of_nonneg (by positivity : 0≤(L n:ℝ)*k*w n)]
    refine (mul_le_mul_of_nonneg_left (abs_neg_log_one_sub_sub_half_sq_le hn) (by positivity)).trans_eq ?_
    unfold Q u
    rw [abs_div,abs_of_pos hWn]
    field_simp [hWn.ne']
  have hF : Tendsto F atTop (𝓝 (τ*k*a₀^2/2)) := by
    have h₀ : Tendsto (fun n ↦ F n-P n) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa [Real.norm_eq_abs] using hErr
    simpa only [sub_add_cancel,zero_add] using h₀.add hP
  refine (Real.continuous_exp.continuousAt.tendsto.comp hF).congr' ?_
  filter_upwards [hw.eventually_gt_atTop 0,hU] with n hWn hn
  have hWn' : 0<W n := by
    change 0<(W n:ℝ) at hWn
    exact_mod_cast hWn
  have han : a n<(W n:ℝ) := (div_lt_one hWn).mp
    ((le_abs_self (u n)).trans_lt (hn.trans_lt (by norm_num)))
  change Real.exp (F n)=(∫⁻ R,ENNReal.ofReal (Real.exp (a n*ginibreWishartFieldCenteredTrace R)) ∂μ n).toReal
  rw [lintegral_exp_ginibreWishartFieldCenteredTrace_eq hk hWn' han,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),Fintype.card_fin]
  congr 1
  unfold F crossoverWishartTraceLog u w
  ring

end NHBandPoisson
