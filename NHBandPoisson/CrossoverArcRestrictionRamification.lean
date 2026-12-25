module

public import NHBandPoisson.CrossoverArcLocalPowerCoordinate
public import NHBandPoisson.CrossoverArcRestrictionRootBranch
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness

/-! When the interpolation derivative is nonzero at a multiple root,
the actual restriction pencil admits a local ramification coordinate. -/

@[expose] public noncomputable section

open Filter Polynomial Set
open scoped ContDiff Topology

namespace NHBandPoisson

private theorem crossoverArc_scalarMultiplier_isInvertible {z : ℂ} (hz : z≠0) :
    (z • ContinuousLinearMap.id ℂ ℂ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g:=z⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_
  all_goals
    ext
    simp [hz]

set_option maxHeartbeats 1000000 in
theorem exists_crossoverArc_analytic_ramified_graph {F : ℂ × ℂ→ℂ} {u s : ℂ}
    (hF : AnalyticAt ℂ F (u,s)) (hZero : F (u,s)=0)
    (hu : deriv (fun z ↦ F (z,s)) u=0) (hs : deriv (fun t ↦ F (u,t)) s≠0)
    (hFiber : ¬∀ᶠ z in 𝓝 u,F (z,s)=0) :
    ∃ m : ℕ,2≤m ∧ ∃ h r : ℂ→ℂ,
      h u=0 ∧ r 0=u ∧ AnalyticAt ℂ h u ∧ AnalyticAt ℂ r 0 ∧ deriv h u≠0 ∧
      (∀ᶠ z in 𝓝 u,r (h z)=z) ∧
      (∀ᶠ t in 𝓝 (0:ℂ),F (r t,s+t^m)=0 ∧ h (r t)=t) ∧
      (∀ᶠ z in 𝓝 (u,s),F z=0 ↔ s+(h z.1)^m=z.2) := by
  let L := fderiv ℂ F (u,s)
  have hL : HasFDerivAt F L (u,s) := hF.differentiableAt.hasFDerivAt
  have hLeft : L (1,0)=0 := by
    have h := (hL.comp u (hasFDerivAt_prodMk_left (𝕜:=ℂ) u s)).hasDerivAt.deriv
    have h' : deriv (fun z ↦ F (z,s)) u=L (1,0) := h
    exact h'.symm.trans hu
  have hRight : L (0,1)≠0 := by
    have h := (hL.comp s (hasFDerivAt_prodMk_right (𝕜:=ℂ) u s)).hasDerivAt.deriv
    have h' : deriv (fun t ↦ F (u,t)) s=L (0,1) := h
    rw [← h']
    exact hs
  have hAct (t : ℂ) : L (0,t)=t*L (0,1) := by
    rw [show ((0,t):ℂ × ℂ)=t • ((0,1):ℂ × ℂ) by simp, L.map_smul,smul_eq_mul]
  have hLin : (L ∘L ContinuousLinearMap.inr ℂ ℂ ℂ)=L (0,1) • ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro t
    change L (0,t)=L (0,1)*t
    exact (hAct t).trans (mul_comm _ _)
  have hD : (fderiv ℂ F (u,s) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    change (L ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible
    rw [hLin]
    exact crossoverArc_scalarMultiplier_isInvertible hRight
  have hC : ContDiffAt ℂ ω F (u,s) := hF.contDiffAt
  have hN : (ω:ℕ∞ω)≠0 := by simp
  let e := hC.implicitFunction hN hD
  have he₀ : e u=s := hC.implicitFunction_apply_self hN hD
  have he : AnalyticAt ℂ e u := (hC.contDiffAt_implicitFunction hN hD).analyticAt
  have hZeroAlong : ∀ᶠ z in 𝓝 u,F (z,e z)=0 :=
    (hC.eventually_apply_implicitFunction hN hD).mono fun _ hz ↦ hz.trans hZero
  have hGraph : ∀ᶠ z in 𝓝 (u,s),F z=0 ↔ e z.1=z.2 := by
    simpa only [hZero,e] using hC.eventually_apply_eq_iff_implicitFunction hN hD
  have hNon : ¬∀ᶠ z in 𝓝 u,e z=e u := by
    intro h
    apply hFiber
    filter_upwards [hZeroAlong,h] with z hz heq
    rwa [heq,he₀] at hz
  have hCritical : deriv e u=0 := by
    have hLE : HasFDerivAt F L (u,e u) := by rw [he₀]; exact hL
    have hT := (hasFDerivAt_id (𝕜:=ℂ) u).prodMk he.differentiableAt.hasDerivAt.hasFDerivAt
    have hComp := hLE.comp u hT
    have hConst : HasFDerivAt (fun z ↦ F (z,e z)) (0 : ℂ→L[ℂ] ℂ) u :=
      (hasFDerivAt_const (𝕜:=ℂ) (0:ℂ) u).congr_of_eventuallyEq hZeroAlong
    have hEq := congrArg (fun F' : ℂ→L[ℂ] ℂ ↦ F' 1) (hComp.unique hConst)
    have h : L (1,deriv e u)=0 := by simpa using hEq
    have hAdd : ((1,deriv e u):ℂ × ℂ)=(1,0)+(0,deriv e u) := by simp
    rw [hAdd, L.map_add,hLeft,zero_add,hAct] at h
    exact (mul_eq_zero.mp h).resolve_right hRight
  obtain ⟨m,hm,h,r,hh₀,hr₀,hh,hr,hD',hL',hR'⟩ :=
    exists_crossoverArc_analytic_power_coordinate he hNon hCritical
  have hR : ∀ᶠ t in 𝓝 (0:ℂ),F (r t,e (r t))=0 :=
    (hr₀ ▸ hr.continuousAt.tendsto).eventually hZeroAlong
  have hNear : ∀ᶠ z in 𝓝 (u,s),e z.1=e u+(h z.1)^m :=
    (continuous_fst.continuousAt.tendsto (x:=(u,s))).eventually (hL'.mono fun _ h ↦ h.1)
  refine ⟨m,hm,h,r,hh₀,hr₀,hh,hr,hD',hL'.mono (fun _ h ↦ h.2),?_,?_⟩
  · filter_upwards [hR,hR'] with t ht ht'
    rw [ht'.1,he₀] at ht
    exact ⟨ht,ht'.2⟩
  · filter_upwards [hGraph,hNear] with z hz hz'
    rwa [hz',he₀] at hz

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_crossoverArcRestrictionPencil_ramification (U V : Finset I) (hVU : V⊆U)
    (A : Matrix I I ℂ) (H η : I→ℂ) (ε σ u s : ℂ)
    (hFiber : crossoverArcRestrictionPencilPolynomial U V A H η ε s σ≠0)
    (hZero : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=0)
    (hu : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u=0)
    (hs : deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u) s≠0) :
    let F (z : ℂ × ℂ) := (crossoverArcRestrictionPencilPolynomial U V A H η ε z.2 σ).eval z.1
    ∃ m : ℕ,2≤m ∧ ∃ h r : ℂ→ℂ,
      h u=0 ∧ r 0=u ∧ AnalyticAt ℂ h u ∧ AnalyticAt ℂ r 0 ∧ deriv h u≠0 ∧
      (∀ᶠ z in 𝓝 u,r (h z)=z) ∧
      (∀ᶠ t in 𝓝 (0:ℂ),F (r t,s+t^m)=0 ∧ h (r t)=t) ∧
      (∀ᶠ z in 𝓝 (u,s),F z=0 ↔ s+(h z.1)^m=z.2) := by
  intro F
  let G (z : ℂ × ℂ) := ((z.2,σ),z.1)
  have hG : AnalyticAt ℂ G (u,s) :=
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (u,s)).prod analyticAt_const).prod
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (u,s))
  have hF : AnalyticAt ℂ F (u,s) :=
    (analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε (G (u,s))).comp hG
  have hD : deriv (fun z ↦ F (z,s)) u=0 :=
    ((crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).hasDerivAt u).deriv.trans hu
  refine exists_crossoverArc_analytic_ramified_graph hF hZero hD hs ?_
  intro h
  apply hFiber
  let P := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  have hP : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  have he : P.eval=fun _ ↦ (0:ℂ) := hP.eq_of_eventuallyEq analyticOnNhd_const h
  exact Polynomial.funext (fun z ↦ (congrFun he z).trans
    (show (0:ℂ[X]).eval z=0 from Polynomial.eval_zero).symm)

end NHBandPoisson
