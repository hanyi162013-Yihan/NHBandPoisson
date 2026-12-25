module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A nonconstant holomorphic germ has a local power coordinate at
each critical point. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

private theorem exists_analytic_pow_root {g : ℂ→ℂ} {u : ℂ} (hg : AnalyticAt ℂ g u)
    (hg₀ : g u≠0) {m : ℕ} (hm : 0<m) :
    ∃ h : ℂ→ℂ,AnalyticAt ℂ h u ∧ h u≠0 ∧ ∀ᶠ z in 𝓝 u,(h z)^m=g z := by
  let c := Complex.exp (Complex.log (g u)/(m:ℂ))
  have hc₀ : c≠0 := Complex.exp_ne_zero _
  have hm₀ : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  let P (z : ℂ) := z^m
  have hc : P c=g u := by
    unfold P c
    rw [← Complex.exp_nat_mul,mul_comm (m:ℂ),div_mul_cancel₀ _ hm₀,Complex.exp_log hg₀]
  have hP : AnalyticAt ℂ P c := analyticAt_id.pow m
  have hDP : deriv P c≠0 := by
    change deriv (fun z : ℂ ↦ z^m) c≠0
    rw [(hasDerivAt_pow m c).deriv]
    exact mul_ne_zero hm₀ (pow_ne_zero _ hc₀)
  let r := hP.hasStrictDerivAt.localInverse P (deriv P c) c hDP
  have hr₀ : r (P c)=c := (hP.hasStrictDerivAt.eventually_left_inverse hDP).self_of_nhds
  have hr : AnalyticAt ℂ r (g u) := hc ▸ hP.analyticAt_localInverse hDP
  have hRight : ∀ᶠ z in 𝓝 (g u),P (r z)=z := hc ▸ hP.hasStrictDerivAt.eventually_right_inverse hDP
  refine ⟨r ∘ g,hr.comp hg,?_,?_⟩
  · change r (g u)≠0
    rw [← hc,hr₀]
    exact hc₀
  · exact hg.continuousAt.tendsto.eventually hRight

theorem exists_crossoverArc_analytic_power_coordinate {f : ℂ→ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f u) (hNonconstant : ¬∀ᶠ z in 𝓝 u,f z=f u) (hCritical : deriv f u=0) :
    ∃ (m : ℕ),2≤m ∧ ∃ h r : ℂ→ℂ,
      h u=0 ∧ r 0=u ∧ AnalyticAt ℂ h u ∧ AnalyticAt ℂ r 0 ∧ deriv h u≠0 ∧
      (∀ᶠ z in 𝓝 u,f z=f u+(h z)^m ∧ r (h z)=z) ∧
      (∀ᶠ t in 𝓝 (0:ℂ),f (r t)=f u+t^m ∧ h (r t)=t) := by
  let F (z : ℂ) := f z-f u
  have hF : AnalyticAt ℂ F u := hf.sub analyticAt_const
  have hNot : ¬∀ᶠ z in 𝓝 u,F z=0 := by
    simpa only [F,sub_eq_zero] using hNonconstant
  obtain ⟨m,g,hg,hg₀,hFac⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNot
  have hAt : F u=(u-u)^m*g u := by simpa only [smul_eq_mul] using hFac.self_of_nhds
  have hm₀ : 0<m := by
    by_contra! h
    have h0 : m=0 := Nat.eq_zero_of_le_zero h
    rw [h0,pow_zero,one_mul] at hAt
    exact hg₀ (hAt.symm.trans (sub_self _))
  have hm : 2≤m := by
    by_contra! hm
    have hm₁ : m=1 := by omega
    have hEq : F =ᶠ[𝓝 u] fun z ↦ (z-u)*g z :=
      hFac.mono (fun z hz ↦ by simpa only [hm₁,pow_one,smul_eq_mul] using hz)
    have hA := ((hasDerivAt_id u).sub_const u).fun_mul hg.differentiableAt.hasDerivAt
    have hB : HasDerivAt F (g u) u := by
      simpa only [id_eq,one_mul,sub_self,zero_mul,add_zero] using hA.congr_of_eventuallyEq hEq
    have hD : HasDerivAt F 0 u := by
      simpa only [hCritical] using hf.differentiableAt.hasDerivAt.sub_const (f u)
    exact hg₀ (hB.unique hD)
  obtain ⟨b,hb,hb₀,hPow⟩ := exists_analytic_pow_root hg hg₀ hm₀
  let h (z : ℂ) := (z-u)*b z
  have hh : AnalyticAt ℂ h u := (analyticAt_id.sub analyticAt_const).mul hb
  have hh₀ : h u=0 := by simp [h]
  have hDh : deriv h u≠0 := by
    have hB := ((hasDerivAt_id u).sub_const u).fun_mul hb.differentiableAt.hasDerivAt
    have hA : HasDerivAt h (b u) u := by
      simpa only [h,id_eq,one_mul,sub_self,zero_mul,add_zero] using hB
    exact hA.deriv.trans_ne hb₀
  let r := hh.hasStrictDerivAt.localInverse h (deriv h u) u hDh
  have hr : AnalyticAt ℂ r 0 := hh₀ ▸ hh.analyticAt_localInverse hDh
  have hr₀ : r 0=u := hh₀ ▸ (hh.hasStrictDerivAt.eventually_left_inverse hDh).self_of_nhds
  have hExact : ∀ᶠ z in 𝓝 u,f z=f u+(h z)^m := by
    filter_upwards [hFac,hPow] with z hz hz'
    change f z-f u=(z-u)^m*g z at hz
    unfold h
    rw [mul_pow,hz']
    linear_combination hz
  have hRight : ∀ᶠ t in 𝓝 (0:ℂ),h (r t)=t := hh₀ ▸ hh.hasStrictDerivAt.eventually_right_inverse hDh
  have hLeft : ∀ᶠ z in 𝓝 u,r (h z)=z := hh.hasStrictDerivAt.eventually_left_inverse hDh
  have hMapped : ∀ᶠ t in 𝓝 (0:ℂ),f (r t)=f u+(h (r t))^m :=
    (hr₀ ▸ hr.continuousAt.tendsto).eventually hExact
  refine ⟨m,hm,h,r,hh₀,hr₀,hh,hr,hDh,hExact.and hLeft,?_⟩
  filter_upwards [hMapped,hRight] with t ht htr
  exact ⟨ht.trans (congrArg (fun z : ℂ ↦ f u+z^m) htr),htr⟩

end NHBandPoisson
