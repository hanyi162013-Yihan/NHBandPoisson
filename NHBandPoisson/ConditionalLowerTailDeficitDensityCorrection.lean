module

public import NHBandPoisson.ConditionalLowerTailDeficitDensity

/-! Pointwise first variation of the small conditional-deficit density. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

/-- The signed first-order density correction at a nonnegative deficit. -/
def lowerTailDeficitDensityCorrection (β t : ℝ) : ℝ :=
  if 0 ≤ t then β*(2*t-β*t^2)*Real.exp (-β*t) else 0

theorem hasDerivAt_deficitDensityCorrectionPrimitive (β t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ β*u^2*Real.exp (-β*u))
      (β*(2*t-β*t^2)*Real.exp (-β*t)) t := by
  have h := (((hasDerivAt_id t).pow 2).const_mul β).mul
    (((hasDerivAt_id t).const_mul (-β)).exp)
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one,Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.pow_apply]
    ring

theorem exponentialPDFReal_eq_deficitKernel (β t : ℝ) :
    exponentialPDFReal β t = if 0 ≤ t then β*Real.exp (-β*t) else 0 := by
  simp [exponentialPDFReal,gammaPDFReal,neg_mul]

theorem lowerTailDeficitDensity_factorization (f : ℝ → ℝ) (β p : ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hv : 0 < 1-t*x) (hp : p ≠ 0) :
    lowerTailDeficitDensity f p x t =
      (1-t*x)⁻¹^2 * Real.exp ((-β*t)/(1-t*x)) *
        (((x-t*x^2)^2 * Real.exp (β/(x-t*x^2)) * f (x-t*x^2)) /
          (Real.exp (β/x)*p)) := by
  let v := 1-t*x
  let u := x-t*x^2
  have hu : u = x*v := by unfold u v; ring
  have hu₀ : 0 < u := hu.symm ▸ mul_pos hx hv
  have hExp : β/x-β/u = (-β*t)/v := by
    rw [hu]
    field_simp [hx.ne',show v ≠ 0 from hv.ne']
    unfold v
    ring
  rw [lowerTailDeficitDensity, ite_eq_left ht]
  change x^2*f u/p = v⁻¹^2 * Real.exp ((-β*t)/v) * (u^2*Real.exp (β/u)*f u/(Real.exp (β/x)*p))
  rw [← hExp,Real.exp_sub]
  field_simp [hp,(Real.exp_pos (β/u)).ne',(Real.exp_pos (β/x)).ne',show v ≠ 0 from hv.ne']
  rw [hu]
  ring

set_option maxHeartbeats 5500000 in
theorem tendsto_lowerTailDeficitDensity_firstCorrection
    {f F : ℝ → ℝ} {β C κ : ℝ} (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*F x) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*F x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hDensitySlope : Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*κ))) (t : ℝ) :
    Tendsto (fun x : ℝ ↦
      (lowerTailDeficitDensity f (F x) x t-exponentialPDFReal β t)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (lowerTailDeficitDensityCorrection β t)) := by
  by_cases ht : 0 ≤ t
  swap
  · simpa only [lowerTailDeficitDensity, lowerTailDeficitDensityCorrection,
      exponentialPDFReal_eq_deficitKernel, ite_eq_right ht, sub_self, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0))
  let H (x : ℝ) := Real.exp (β/x)*F x
  let G (x : ℝ) := x^2*Real.exp (β/x)*f x
  let u (x : ℝ) := x-t*x^2
  let v (x : ℝ) := 1-t*x
  let R (x : ℝ) := G (u x)/H x
  let V (x : ℝ) := (v x)⁻¹^2 * Real.exp ((-β*t)/v x)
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
    simpa only [u,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have huRatio : Tendsto (fun x : ℝ ↦ u x/x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine hvT.congr' ?_
    filter_upwards [hPos] with x hx
    rw [huEq,mul_comm x,mul_div_cancel_right₀ _ hx.ne']
  have hHPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < H x := hTail.eventually (Ioi_mem_nhds hC)
  have hRSlope : Tendsto (fun x : ℝ ↦ (R x-β)/x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hU := (hDensitySlope.comp hu).mul huRatio
    rw [mul_one] at hU
    have hD := (hU.sub (hSlope.const_mul β)).div hTail hC.ne'
    rw [sub_self,zero_div] at hD
    refine hD.congr' ?_
    filter_upwards [hPos,huPos,hHPos] with x hx hU hH
    change (((G (u x)-β*C)/u x)*(u x/x)-β*((H x-C)/x))/H x = ((G (u x)/H x)-β)/x
    field_simp [hx.ne',hU.ne',hH.ne']
    ring
  have hvD : HasDerivAt v (-t) 0 := by
    simpa only [v,id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul t).const_sub 1
  have hVD : HasDerivAt V ((2*t-β*t^2)*Real.exp (-β*t)) 0 := by
    have hI := hvD.inv (by simp [v])
    have h := (hI.pow 2).mul ((hI.const_mul (-β*t)).exp)
    convert h using 1
    · funext x
      simp only [V,div_eq_mul_inv,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply]
    · simp only [Pi.inv_apply,v,mul_zero,sub_zero,one_pow,inv_one,mul_one,div_one,neg_neg]
      norm_num
      ring
  have hV₀ : V 0 = Real.exp (-β*t) := by simp [V,v]
  have hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-β*t))) := by
    rw [← hV₀]
    exact hVD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hVSlope : Tendsto (fun x : ℝ ↦ (V x-Real.exp (-β*t))/x)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*t-β*t^2)*Real.exp (-β*t))) := by
    simpa only [hV₀,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hVD.tendsto_slope_zero_right
  rw [lowerTailDeficitDensityCorrection,ite_eq_left ht]
  have h := (hV.mul hRSlope).add (hVSlope.const_mul β)
  rw [mul_zero,zero_add,← mul_assoc] at h
  refine h.congr' ?_
  filter_upwards [hPos,hvPos,hHPos] with x hx hv hH
  have hf : F x ≠ 0 := fun h ↦ hH.ne' (by simp [H,h])
  rw [lowerTailDeficitDensity_factorization f β (F x) hx ht hv hf,
    exponentialPDFReal_eq_deficitKernel,ite_eq_left ht]
  change V x*((R x-β)/x)+β*((V x-Real.exp (-β*t))/x) =
    (V x*R x-β*Real.exp (-β*t))/x
  ring

end NHBandPoisson
