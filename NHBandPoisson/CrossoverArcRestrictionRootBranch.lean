module

public import NHBandPoisson.CrossoverArcRestrictionVelocity
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The actual restriction pencil admits a holomorphic root germ in
both interpolation variables at every simple root. -/

@[expose] public noncomputable section

open Matrix Polynomial Filter
open scoped Topology ContDiff

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem analyticAt_eval_crossoverArcRestrictionPencilPolynomial
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε : ℂ)
    (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦
      (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2) x := by
  simp only [eval_crossoverArcRestrictionPencilPolynomial U V hVU,Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro π _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  have hs : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦ z.1.1) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt x
  have hσ : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦ z.1.2) x :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt x
  have hu : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦ z.2) x :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt x
  by_cases hπ : π i=i
  · have hG : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦ crossoverArcRestrictionWeight U V z.1.1 i) x := by
      by_cases hi : i∈U <;> by_cases hj : i∈V <;>
        simp only [crossoverArcRestrictionWeight,hi,hj,ite_true,ite_false]
      · exact analyticAt_const
      · exact analyticAt_const.sub hs
      · exact analyticAt_const
      · exact analyticAt_const
    have h : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦
        (H i-z.2)*crossoverArcRestrictionWeight U V z.1.1 i+z.1.2*η i) x :=
      ((analyticAt_const.sub hu).mul hG).add (hσ.mul analyticAt_const)
    have hA : AnalyticAt ℂ (fun _ : (ℂ × ℂ) × ℂ ↦ A i i) x := analyticAt_const
    have hε : AnalyticAt ℂ (fun _ : (ℂ × ℂ) × ℂ ↦ ε) x := analyticAt_const
    convert hA.add (hε.mul h) using 1
    funext z
    simp [crossoverArcRestrictionMatrix,hπ]
  · simpa only [crossoverArcRestrictionMatrix,Matrix.add_apply,Matrix.diagonal_apply_ne _ hπ,add_zero]
      using (analyticAt_const : AnalyticAt ℂ (fun _ : (ℂ × ℂ) × ℂ ↦ A (π i) i) x)

private theorem crossoverArc_scalarCLM_isInvertible {z : ℂ} (hz : z≠0) :
    (z • ContinuousLinearMap.id ℂ ℂ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g:=z⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_
  all_goals
    ext
    simp [hz]

set_option maxHeartbeats 950000 in
theorem exists_analytic_crossoverArcRestrictionPencil_rootBranch
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ)
    (hRoot : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=0)
    (hSimple : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u≠0) :
    ∃ e : ℂ × ℂ → ℂ, e (s,σ)=u ∧ AnalyticAt ℂ e (s,σ) ∧
      (∀ᶠ z in 𝓝 (s,σ),
        (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2).eval (e z)=0) ∧
      (∀ᶠ z in 𝓝 ((s,σ),u),
        (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2=0 ↔
          e z.1=z.2) := by
  let x : (ℂ × ℂ) × ℂ := ((s,σ),u)
  let F (z : (ℂ × ℂ) × ℂ) : ℂ :=
    (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2
  have hF : ContDiffAt ℂ ω F x :=
    (analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε x).contDiffAt
  have hFn : (ω:ℕ∞ω)≠0 := by simp
  have hD : (fderiv ℂ F x ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    have hInr : HasFDerivAt (fun z : ℂ ↦ ((s,σ),z))
        (ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) u :=
      (hasFDerivAt_const (𝕜:=ℂ) (s,σ) u).prodMk (hasFDerivAt_id u)
    have h₁ := (hF.differentiableAt hFn).hasFDerivAt.comp u hInr
    let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    have h₂ : HasDerivAt (F ∘ Prod.mk (s,σ)) (p.derivative.eval u) u := p.hasDerivAt u
    rw [← h₁.fderiv,h₂.hasFDerivAt.fderiv]
    convert crossoverArc_scalarCLM_isInvertible hSimple using 1
    ext
    simp [p,smul_eq_mul,mul_comm]
  let e := hF.implicitFunction hFn hD
  have hFx : F x=0 := hRoot
  refine ⟨e,hF.implicitFunction_apply_self hFn hD,
    (hF.contDiffAt_implicitFunction hFn hD).analyticAt,?_,?_⟩
  · exact (hF.eventually_apply_implicitFunction hFn hD).mono (fun _ h ↦ h.trans hFx)
  · simpa only [F,x,hFx] using hF.eventually_apply_eq_iff_implicitFunction hFn hD

end NHBandPoisson
