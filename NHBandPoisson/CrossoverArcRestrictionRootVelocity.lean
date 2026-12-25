module

public import NHBandPoisson.CrossoverArcRestrictionRootBranch
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The root and its source velocity are both holomorphic in the
interpolation parameter on a regular branch. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial
open scoped Topology

namespace NHBandPoisson

theorem analyticAt_crossoverArcRoot_slice_and_velocity {e : ℂ × ℂ → ℂ} {s σ : ℂ}
    (he : AnalyticAt ℂ e (s,σ)) :
    AnalyticAt ℂ (fun t ↦ e (t,σ)) s ∧
      AnalyticAt ℂ (fun t ↦ deriv (fun v ↦ e (t,v)) σ) s := by
  have hSlice : AnalyticAt ℂ (fun t : ℂ ↦ (t,σ)) s := analyticAt_id.prod analyticAt_const
  refine ⟨he.fun_comp_of_eq hSlice rfl,?_⟩
  let D := ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),(1:ℂ))
  have hF : AnalyticAt ℂ (fun t ↦ fderiv ℂ e (t,σ)) s :=
    he.fderiv.fun_comp_of_eq hSlice rfl
  have hEval : AnalyticAt ℂ (fun t ↦ (fderiv ℂ e (t,σ)) (0,1)) s :=
    (D.analyticAt _).fun_comp_of_eq hF rfl
  apply hEval.congr
  have hNear : ∀ᶠ t in 𝓝 s, AnalyticAt ℂ e (t,σ) :=
    hSlice.continuousAt.tendsto.eventually he.eventually_analyticAt
  filter_upwards [hNear] with t ht
  have hInr : HasFDerivAt (fun v : ℂ ↦ (t,v)) (ContinuousLinearMap.inr ℂ ℂ ℂ) σ :=
    (hasFDerivAt_const (𝕜:=ℂ) t σ).prodMk (hasFDerivAt_id σ)
  have hD := ht.differentiableAt.hasFDerivAt.comp σ hInr
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
    using hD.hasDerivAt.deriv.symm

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

set_option maxHeartbeats 850000 in
theorem crossoverArcRestrictionPencil_rootBranch_directional_deriv
    (U V : Finset I) (hVU : V⊆U) (A Q : M) (H η : I→ℂ) (j : I)
    (ε s σ α β : ℂ) (e : ℂ × ℂ → ℂ) (hε : ε≠0) (hQ : Q.det=1)
    (he : AnalyticAt ℂ e (s,σ))
    (hRoot : ∀ᶠ z in 𝓝 (s,σ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2).eval (e z)=0)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ (e (s,σ))
    let G := Matrix.diagonal (crossoverArcRestrictionWeight U V s)
    let B := Matrix.diagonal (fun i ↦ α*(H i-e (s,σ))*crossoverArcRestrictionWeightSlope U V i+β*η i)
    (∀ i, (Y*Q) i j=0) →
    HasDerivAt (fun t ↦ e (s+α*t,σ+β*t))
      (crossoverArcPinnedCofactor Y Q B j/crossoverArcPinnedCofactor Y Q G j) 0 := by
  intro Y G B hPin
  let g (t : ℂ) := (s+α*t,σ+β*t)
  let u := e ∘ g
  have h₁ : HasDerivAt (fun t : ℂ ↦ s+α*t) α 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul α).const_add s
  have h₂ : HasDerivAt (fun t : ℂ ↦ σ+β*t) β 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul β).const_add σ
  have hg : DifferentiableAt ℂ g 0 :=
    (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt).differentiableAt
  have hg₀ : g 0=(s,σ) := by simp [g]
  have hu₀ : u 0=e (s,σ) := by simp [u,hg₀]
  have he' : DifferentiableAt ℂ e (g 0) := hg₀.symm ▸ he.differentiableAt
  have hu := (he'.comp 0 hg).hasDerivAt
  have hT : Tendsto g (𝓝 0) (𝓝 (s,σ)) := hg₀ ▸ hg.continuousAt.tendsto
  have hRoot' : ∀ᶠ t in 𝓝 (0:ℂ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+α*t) (σ+β*t)).eval (u t)=0 :=
    hT.eventually hRoot
  have hv := crossoverArcRestrictionPencil_velocity U V hVU A Q H η j ε s σ α β u
    (deriv u 0) hε hQ hu (by simpa only [hu₀] using hPin) hSep hRoot'
  rw [hu₀] at hv
  exact hu.congr_deriv hv

end NHBandPoisson
