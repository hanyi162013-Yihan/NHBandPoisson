module

public import NHBandPoisson.CrossoverArcRestrictionCanonicalTrace
public import NHBandPoisson.CrossoverArcTraceDerivative

/-! The interpolation velocity of a simple branch and the antiholomorphic
derivative of the canonical root trace. -/

@[expose] public noncomputable section

open Polynomial Matrix Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcRestrictionInterpolationVelocity (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ u : ℂ) : ℂ :=
  -deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u) s/
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u

set_option maxHeartbeats 1000000 in
theorem deriv_crossoverArcRestrictionRootBranch_s_eq_velocity
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ)
    (e : ℂ × ℂ → ℂ) (he : AnalyticAt ℂ e (s,σ))
    (hR : ∀ᶠ z in 𝓝 (s,σ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2).eval (e z)=0)
    (hSimple : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval (e (s,σ))≠0) :
    deriv (fun t ↦ e (t,σ)) s=crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ (e (s,σ)) := by
  let u := e (s,σ)
  let d := deriv (fun t ↦ e (t,σ)) s
  let F (z : (ℂ × ℂ) × ℂ) :=
    (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2
  let L := fderiv ℂ F ((s,σ),u)
  let a := L ((1,0),0)
  let b := L (0,1)
  have hF : HasFDerivAt F L ((s,σ),u) :=
    (analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε
      ((s,σ),u)).differentiableAt.hasFDerivAt
  have hPair : HasFDerivAt (fun t : ℂ ↦ (t,σ)) (ContinuousLinearMap.inl ℂ ℂ ℂ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const (𝕜:=ℂ) σ s)
  have hE : HasDerivAt (fun t ↦ e (t,σ)) d s := by
    have hP : AnalyticAt ℂ (fun t : ℂ ↦ (t,σ)) s := analyticAt_id.prod analyticAt_const
    exact (he.fun_comp_of_eq hP rfl).differentiableAt.hasDerivAt
  have ha : HasDerivAt (fun t ↦ F ((t,σ),u)) a s := by
    simpa [a,Function.comp_def] using
      (hF.comp s (hPair.prodMk (hasFDerivAt_const (𝕜:=ℂ) u s))).hasDerivAt
  have hb : HasDerivAt (fun t ↦ F ((s,σ),t)) b u := by
    simpa [b,Function.comp_def] using
      (hF.comp u ((hasFDerivAt_const (𝕜:=ℂ) (s,σ) u).prodMk (hasFDerivAt_id u))).hasDerivAt
  have hd : HasDerivAt (fun t ↦ F ((t,σ),e (t,σ))) (L ((1,0),d)) s := by
    simpa [Function.comp_def] using (hF.comp s (hPair.prodMk hE.hasFDerivAt)).hasDerivAt
  have hZ : HasDerivAt (fun t ↦ F ((t,σ),e (t,σ))) 0 s :=
    (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq (hPair.continuousAt.tendsto.eventually hR)
  have hLin := hd.unique hZ
  have hVec : (((1:ℂ),(0:ℂ)),d)=(((1:ℂ),(0:ℂ)),0)+d • ((0:ℂ × ℂ),(1:ℂ)) := by
    ext <;> simp
  rw [hVec,map_add,map_smul,smul_eq_mul] at hLin
  have hb' : b=(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u :=
    hb.unique ((crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).hasDerivAt u)
  have hb₀ : b≠0 := hb' ▸ hSimple
  have hd' : d=-a/b := (eq_div_iff hb₀).mpr (by change d*b=-a; change a+d*b=0 at hLin; linear_combination hLin)
  unfold crossoverArcRestrictionInterpolationVelocity
  change d=-(deriv (fun t ↦ F ((t,σ),u)) s)/
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u
  rw [ha.deriv,← hb']
  exact hd'

set_option maxHeartbeats 1700000 in
theorem crossoverWirtingerBar_crossoverArcRestrictionTrace
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ)
    {f : ℂ→ℂ} (hf : Differentiable ℝ f)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable)
    (hDegree : ∀ᶠ z in 𝓝 (s,σ),
      let p := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
      p≠0 ∧ p.natDegree≤(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).natDegree) :
    crossoverWirtingerBar (crossoverArcRestrictionTrace U V A H η ε σ f) s=
      ∑ u∈(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).roots.toFinset,
        crossoverArcRestrictionRootWeight U V A H η ε s σ u*
        star (crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ u)*crossoverWirtingerBar f u := by
  let p (z : ℂ × ℂ) := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
  let R := (p (s,σ)).roots.toFinset
  obtain ⟨e,hE,hA,hEnum⟩ := exists_analytic_crossoverArcRestrictionPencil_rootEnumeration
    U V hVU A H η ε (s,σ) hSep hDegree
  let u (i : R) (t : ℂ) := e i (t,σ)
  let w (i : R) (t : ℂ) := deriv (fun v ↦ e i (t,v)) σ
  have hNhd : ∀ᶠ z in 𝓝 (s,σ), ∀ i : R, AnalyticAt ℂ (e i) z :=
    Filter.eventually_all.mpr fun i ↦ (hA i).eventually_analyticAt
  have hEval : ∀ᶠ z in 𝓝 (s,σ), ∀ i : R, (p z).eval (e i z)=0 := by
    filter_upwards [hEnum] with z hz
    intro i
    have hi : e i z∈(p z).roots.toFinset := by
      rw [hz.2.2]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
  have hChart : ∀ᶠ z in 𝓝 (s,σ),∀ i : R,
      deriv (fun v ↦ e i (z.1,v)) z.2=crossoverArcRestrictionRootWeight U V A H η ε z.1 z.2 (e i z) := by
    filter_upwards [hEnum,hDegree,hNhd,hEval,hEval.eventually_nhds] with z hz hd hAn hr hrN
    intro i
    have hs : (p z).Separable :=
      (Polynomial.nodup_roots_iff_of_splits hd.1 (IsAlgClosed.splits _)).1 hz.1
    exact deriv_crossoverArcRestrictionRootBranch_sigma_eq_weight U V hVU A H η ε z.1 z.2 (e i)
      (hAn i) (hrN.mono fun _ h ↦ h i) (eval_derivative_ne_zero_of_root_separable hs (hr i))
  have hSlice : Tendsto (fun t : ℂ ↦ (t,σ)) (𝓝 s) (𝓝 (s,σ)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hTrace : crossoverArcRestrictionTrace U V A H η ε σ f=ᶠ[𝓝 s] fun t ↦ ∑ i : R,w i t*f (u i t) := by
    filter_upwards [hSlice.eventually hEnum,hSlice.eventually hChart] with t ht hv
    unfold crossoverArcRestrictionTrace
    change (∑ x∈(p (t,σ)).roots.toFinset,
      crossoverArcRestrictionRootWeight U V A H η ε t σ x*f x)=∑ i : R,w i t*f (u i t)
    rw [ht.2.2,Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ x*f (u i t)) (hv i).symm
    · exact fun _ _ _ _ h ↦ ht.2.1 h
  have hVel (i : R) : deriv (u i) s=
      crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ (u i s) :=
    deriv_crossoverArcRestrictionRootBranch_s_eq_velocity U V hVU A H η ε s σ (e i) (hA i)
      (hEval.mono fun _ h ↦ h i) (eval_derivative_ne_zero_of_root_separable hSep (hEval.self_of_nhds i))
  have hU (i : R) : HasDerivAt (u i) (deriv (u i) s) s :=
    (analyticAt_crossoverArcRoot_slice_and_velocity (hA i)).1.differentiableAt.hasDerivAt
  have hW (i : R) : HasDerivAt (w i) (deriv (w i) s) s :=
    (analyticAt_crossoverArcRoot_slice_and_velocity (hA i)).2.differentiableAt.hasDerivAt
  have hG : crossoverWirtingerBar (crossoverArcRestrictionTrace U V A H η ε σ f) s=
      crossoverWirtingerBar (fun t ↦ ∑ i : R,w i t*f (u i t)) s := by
    simp only [crossoverWirtingerBar,hTrace.fderiv_eq (𝕜:=ℝ)]
  rw [hG,crossoverWirtingerBar_weighted_rootTrace u w f s _ _ hU hW (fun _ ↦ hf _)]
  have hBase := hEnum.self_of_nhds
  change _=∑ x∈R,
    crossoverArcRestrictionRootWeight U V A H η ε s σ x*
    star (crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ x)*crossoverWirtingerBar f x
  conv_rhs => rw [show R=Finset.univ.image (fun i : R ↦ u i s) from hBase.2.2]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hVel i,show w i s=_ from hChart.self_of_nhds i]
  · exact fun _ _ _ _ h ↦ hBase.2.1 h

end NHBandPoisson
