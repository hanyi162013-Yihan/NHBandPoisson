module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

/-! Moving a small positive cutoff by a multiple of its square gives
an exponential lower-tail ratio and an explicit first correction. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 5200000 in
theorem tendsto_lowerTailRatio_and_firstCorrection {F : ℝ → ℝ} {β C κ : ℝ} (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*F x) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*F x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ))
    (t : ℝ) :
    Tendsto (fun x : ℝ ↦ F (x-t*x^2)/F x) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-β*t))) ∧
    Tendsto (fun x : ℝ ↦ (F (x-t*x^2)/F x-Real.exp (-β*t))/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t))) := by
  let H (x : ℝ) := Real.exp (β/x)*F x
  let u (x : ℝ) := x-t*x^2
  let v (x : ℝ) := 1-t*x
  let R (x : ℝ) := H (u x)/H x
  let L (x : ℝ) := Real.exp ((-β*t)/v x)
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hv : ContinuousAt v 0 := by unfold v; fun_prop
  have hvT : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [v,mul_zero,sub_zero] using hv.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hvPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < v x := hvT.eventually (Ioi_mem_nhds zero_lt_one)
  have huEq (x : ℝ) : u x = x*v x := by unfold u v; ring
  have huPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < u x := by
    filter_upwards [hPos,hvPos] with x hx hv
    rw [huEq]
    exact mul_pos hx hv
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ huPos
    have h : ContinuousAt u 0 := by unfold u; fun_prop
    have he : u 0 = 0 := by simp [u]
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rwa [he] at h'
  have huRatio : Tendsto (fun x : ℝ ↦ u x/x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine hvT.congr' ?_
    filter_upwards [hPos] with x hx
    rw [huEq,mul_comm x,mul_div_cancel_right₀ _ hx.ne']
  have hHU : Tendsto (fun x : ℝ ↦ H (u x)) (𝓝[>] (0:ℝ)) (𝓝 C) := hTail.comp hu
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hH : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 C) := hTail
    have h := hHU.div hH hC.ne'
    rw [div_self hC.ne'] at h
    exact h.congr fun x ↦ by simp only [Pi.div_apply,R]
  have hHPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < H x := hTail.eventually (Ioi_mem_nhds hC)
  have hRSlope : Tendsto (fun x : ℝ ↦ (R x-1)/x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hU := (hSlope.comp hu).mul huRatio
    rw [mul_one] at hU
    have hD := (hU.sub hSlope).div hTail hC.ne'
    rw [sub_self,zero_div] at hD
    refine hD.congr' ?_
    filter_upwards [hPos,huPos,hHPos] with x hx hU hH
    change (((H (u x)-C)/u x)*(u x/x)-(H x-C)/x)/H x = ((H (u x)/H x)-1)/x
    field_simp [hx.ne',hU.ne',hH.ne']
    ring
  have hvD : HasDerivAt v (-t) 0 := by
    simpa only [v,id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul t).const_sub 1
  have hLD : HasDerivAt L (-(β*t^2)*Real.exp (-β*t)) 0 := by
    have h := ((hvD.inv (by simp [v])).const_mul (-β*t)).exp
    convert h using 1
    · funext x
      simp only [L,div_eq_mul_inv,Pi.inv_apply]
    · simp only [Pi.inv_apply,v,mul_zero,sub_zero,one_pow,inv_one,mul_one,div_one,neg_neg]
      ring
  have hL₀ : L 0 = Real.exp (-β*t) := by simp [L,v]
  have hL : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-β*t))) := by
    rw [← hL₀]
    exact hLD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hLSlope : Tendsto (fun x : ℝ ↦ (L x-Real.exp (-β*t))/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t))) := by
    simpa only [hL₀,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hLD.tendsto_slope_zero_right
  have hEq : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), L x*R x = F (u x)/F x := by
    filter_upwards [hPos,hvPos,huPos,hHPos] with x hx hv hU hH
    have he : β/x-β/u x = (-β*t)/v x := by
      rw [huEq]
      field_simp [hx.ne',hv.ne']
      unfold v
      ring
    have hf : F x ≠ 0 := fun h ↦ hH.ne' (by simp [H,h])
    unfold L R H
    rw [← he,Real.exp_sub]
    field_simp [(Real.exp_pos (β/x)).ne',(Real.exp_pos (β/u x)).ne',hf]
  constructor
  · have h := hL.mul hR
    rw [mul_one] at h
    exact h.congr' hEq
  · have h := (hL.mul hRSlope).add hLSlope
    rw [mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [hEq] with x hEq
    change L x*((R x-1)/x)+(L x-Real.exp (-β*t))/x =
      (F (u x)/F x-Real.exp (-β*t))/x
    rw [← hEq]
    ring

end NHBandPoisson
