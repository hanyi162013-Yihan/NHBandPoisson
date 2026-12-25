module

public import NHBandPoisson.CrossoverArcRestrictionRamification
public import NHBandPoisson.CrossoverArcRestrictionCanonicalTrace
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! On the ramified chart of a transverse branch, multiplying the
cofactor root weight by the vanishing power removes its pole. -/

@[expose] public noncomputable section

open Filter Polynomial
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem exists_crossoverArcRestrictionPencil_ramified_weight (U V : Finset I) (hVU : V⊆U)
    (A : Matrix I I ℂ) (H η : I→ℂ) (ε σ u s : ℂ) {m : ℕ} (hm : 2≤m) (r : ℂ→ℂ)
    (hr : AnalyticAt ℂ r 0) (hr₀ : r 0=u)
    (hRoot : ∀ᶠ t in 𝓝 (0:ℂ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+t^m) σ).eval (r t)=0)
    (hs : deriv (fun z ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε z σ).eval u) s≠0) :
    ∃ b : ℂ→ℂ,AnalyticAt ℂ b 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+t^m) σ).derivative.eval (r t)≠0 ∧
      crossoverArcRestrictionRootWeight U V A H η ε (s+t^m) σ (r t)*t^(m-1)=b t := by
  let E := (ℂ × ℂ) × ℂ
  let F (z : E) := (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2
  let φ (t : ℂ) : E := ((s+t^m,σ),r t)
  let L (t : ℂ) := fderiv ℂ F (φ t)
  let S (t : ℂ) := L t ((1,0),0)
  let U₀ (t : ℂ) := L t (0,1)
  let C (t : ℂ) := L t ((0,1),0)
  have hA (t : ℂ) : AnalyticAt ℂ F (φ t) :=
    analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε (φ t)
  have hL (t : ℂ) : HasFDerivAt F (L t) (φ t) := (hA t).differentiableAt.hasFDerivAt
  have hU (t : ℂ) : U₀ t=
      (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+t^m) σ).derivative.eval (r t) := by
    let T : ℂ→L[ℂ] E := (0 : ℂ→L[ℂ] ℂ × ℂ).prod (ContinuousLinearMap.id ℂ ℂ)
    have hIn : HasFDerivAt (fun z : ℂ ↦ ((s+t^m,σ),z)) T (r t) :=
      (hasFDerivAt_const (𝕜:=ℂ) (s+t^m,σ) (r t)).prodMk (hasFDerivAt_id (r t))
    have hD := (hL t).comp (r t) hIn
    have hP := (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+t^m) σ).hasDerivAt (r t)
    have hEq := congrArg (fun D : ℂ→L[ℂ] ℂ ↦ D 1) (hD.unique hP.hasFDerivAt)
    change L t (T 1)=(1:ℂ) • _ at hEq
    have hT : T 1=(0,1) := by
      change ((0:ℂ × ℂ),(1:ℂ))=(0,1)
      rfl
    simpa only [U₀,hT,one_smul] using hEq
  have hS (t : ℂ) : S t=
      deriv (fun z ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε z σ).eval (r t)) (s+t^m) := by
    have hQ := (hasFDerivAt_id (𝕜:=ℂ) (s+t^m)).prodMk (hasFDerivAt_const (𝕜:=ℂ) σ (s+t^m))
    have hD := (hL t).comp (s+t^m) (hQ.prodMk (hasFDerivAt_const (𝕜:=ℂ) (r t) (s+t^m)))
    have hEq := hD.hasDerivAt.deriv.symm
    simpa [S,F,Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply] using hEq
  have hC (t : ℂ) : C t=
      deriv (fun z ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+t^m) z).eval (r t)) σ := by
    have hQ := (hasFDerivAt_const (𝕜:=ℂ) (s+t^m) σ).prodMk (hasFDerivAt_id (𝕜:=ℂ) σ)
    have hD := (hL t).comp σ (hQ.prodMk (hasFDerivAt_const (𝕜:=ℂ) (r t) σ))
    have hEq := hD.hasDerivAt.deriv.symm
    simpa [C,F,Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply] using hEq
  have hm₀ : 0<m := by omega
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm₀.ne'
  have hS₀ : S 0≠0 := by rw [hS,hr₀,zero_pow hm₀.ne',add_zero]; exact hs
  have hφ : AnalyticAt ℂ φ 0 :=
    ((analyticAt_const.add (analyticAt_id.pow m)).prod analyticAt_const).prod hr
  have hAnalL : AnalyticAt ℂ L 0 := (hA 0).fderiv.comp hφ
  have hAnalS : AnalyticAt ℂ S 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ (((1,0),0):E)).analyticAt (L 0)).comp hAnalL
  have hAnalC : AnalyticAt ℂ C 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ (((0,1),0):E)).analyticAt (L 0)).comp hAnalL
  let b (t : ℂ) := C t*deriv r t/((m:ℂ)*S t)
  have hb : AnalyticAt ℂ b 0 :=
    (hAnalC.mul hr.deriv).div (analyticAt_const.mul hAnalS) (mul_ne_zero hmC hS₀)
  have hChain : ∀ᶠ t in 𝓝 (0:ℂ),
      ((m:ℂ)*t^(m-1))*S t+(deriv r t)*U₀ t=0 := by
    filter_upwards [eventually_eventually_nhds.2 hRoot,hr.eventually_analyticAt] with t hZero hrt
    let v := (m:ℂ)*t^(m-1)
    let w := deriv r t
    have hFirst : HasDerivAt (fun z : ℂ ↦ s+z^m) v t := (hasDerivAt_pow m t).const_add s
    let T : ℂ→L[ℂ] E := ((ContinuousLinearMap.toSpanSingleton ℂ v).prod 0).prod
      (ContinuousLinearMap.toSpanSingleton ℂ w)
    have hφ' : HasFDerivAt φ T t :=
      (hFirst.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜:=ℂ) σ t)).prodMk
        hrt.differentiableAt.hasDerivAt.hasFDerivAt
    have hD := (hL t).comp t hφ'
    have h0 : HasFDerivAt (F ∘ φ) (0 : ℂ→L[ℂ] ℂ) t :=
      (hasFDerivAt_const (𝕜:=ℂ) (0:ℂ) t).congr_of_eventuallyEq hZero
    have he := congrArg (fun D : ℂ→L[ℂ] ℂ ↦ D 1) (hD.unique h0)
    change L t (T 1)=0 at he
    have hT : T 1=((v,0),w) := by
      change (((1:ℂ) • v,0),(1:ℂ) • w)=((v,0),w)
      simp only [one_smul]
    have he' : L t ((v,0),w)=0 := by simpa only [hT] using he
    rw [show (((v,0),w):E)=v • (((1,0),0):E)+w • ((0,1):E) by simp,
      (L t).map_add,(L t).map_smul,(L t).map_smul,smul_eq_mul,smul_eq_mul] at he'
    exact he'
  refine ⟨b,hb,?_⟩
  have hNE : ∀ᶠ t in 𝓝 (0:ℂ),S t≠0 := hAnalS.continuousAt.eventually_ne hS₀
  have hT : ∀ᶠ t in 𝓝[≠] (0:ℂ),t≠0 := self_mem_nhdsWithin
  filter_upwards [hChain.filter_mono nhdsWithin_le_nhds,hNE.filter_mono nhdsWithin_le_nhds,hT]
    with t hc ht ht₀
  have hUt : U₀ t≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at hc
    exact (mul_ne_zero (mul_ne_zero hmC (pow_ne_zero _ ht₀)) ht) hc
  refine ⟨(hU t) ▸ hUt,?_⟩
  unfold crossoverArcRestrictionRootWeight b
  rw [← hC,← hU]
  field_simp [hUt,hmC,ht]
  linear_combination -(C t)*hc

end NHBandPoisson
