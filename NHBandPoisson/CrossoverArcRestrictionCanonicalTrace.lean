module

public import NHBandPoisson.CrossoverArcRestrictionRootEnumeration
public import NHBandPoisson.CrossoverArcRestrictionRootVelocity

/-! The cofactor trace has a canonical simple-root weight depending
only on the pencil. It agrees locally with the holomorphic branches. -/

@[expose] public noncomputable section

open Polynomial Matrix Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcRestrictionRootWeight (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ u : ℂ) : ℂ :=
  -deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε s t).eval u) σ/
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u

set_option maxHeartbeats 1250000 in
theorem deriv_crossoverArcRestrictionRootBranch_sigma_eq_weight
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ)
    (e : ℂ × ℂ → ℂ) (he : AnalyticAt ℂ e (s,σ))
    (hR : ∀ᶠ z in 𝓝 (s,σ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2).eval (e z)=0)
    (hSimple : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval (e (s,σ))≠0) :
    deriv (fun t ↦ e (s,t)) σ=crossoverArcRestrictionRootWeight U V A H η ε s σ (e (s,σ)) := by
  let u := e (s,σ)
  let d := deriv (fun t ↦ e (s,t)) σ
  let F (z : (ℂ × ℂ) × ℂ) :=
    (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2
  let L := fderiv ℂ F ((s,σ),u)
  let a := L ((0,1),0)
  let b := L (0,1)
  have hF : HasFDerivAt F L ((s,σ),u) :=
    (analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε
      ((s,σ),u)).differentiableAt.hasFDerivAt
  have hPair : HasFDerivAt (fun t : ℂ ↦ (s,t)) (ContinuousLinearMap.inr ℂ ℂ ℂ) σ :=
    (hasFDerivAt_const (𝕜:=ℂ) s σ).prodMk (hasFDerivAt_id σ)
  have hE : HasDerivAt (fun t ↦ e (s,t)) d σ := by
    have hP : AnalyticAt ℂ (fun t : ℂ ↦ (s,t)) σ := analyticAt_const.prod analyticAt_id
    exact (he.fun_comp_of_eq hP rfl).differentiableAt.hasDerivAt
  have hN := hPair.prodMk (hasFDerivAt_const (𝕜:=ℂ) u σ)
  have hU := (hasFDerivAt_const (𝕜:=ℂ) (s,σ) u).prodMk (hasFDerivAt_id u)
  have hG := hPair.prodMk hE.hasFDerivAt
  have ha : HasDerivAt (fun t ↦ F ((s,t),u)) a σ := by
    simpa [a,Function.comp_def] using (hF.comp σ hN).hasDerivAt
  have hb : HasDerivAt (fun t ↦ F ((s,σ),t)) b u := by
    simpa [b,Function.comp_def] using (hF.comp u hU).hasDerivAt
  have hd : HasDerivAt (fun t ↦ F ((s,t),e (s,t))) (L ((0,1),d)) σ := by
    simpa [Function.comp_def] using (hF.comp σ hG).hasDerivAt
  have hZ : HasDerivAt (fun t ↦ F ((s,t),e (s,t))) 0 σ :=
    (hasDerivAt_const σ (0:ℂ)).congr_of_eventuallyEq (hPair.continuousAt.tendsto.eventually hR)
  have hLin := hd.unique hZ
  have hVec : (((0:ℂ),(1:ℂ)),d)=(((0:ℂ),(1:ℂ)),0)+d • ((0:ℂ × ℂ),(1:ℂ)) := by
    ext <;> simp
  rw [hVec,map_add,map_smul,smul_eq_mul] at hLin
  have hb' : b=(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u :=
    hb.unique ((crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).hasDerivAt u)
  have hb₀ : b≠0 := hb' ▸ hSimple
  have hd' : d=-a/b := (eq_div_iff hb₀).mpr (by change d*b=-a; change a+d*b=0 at hLin; linear_combination hLin)
  unfold crossoverArcRestrictionRootWeight
  change d=-(deriv (fun t ↦ F ((s,t),u)) σ)/
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u
  rw [ha.deriv,← hb']
  exact hd'

def crossoverArcRestrictionTrace (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε σ : ℂ) (f : ℂ→ℂ) (s : ℂ) : ℂ :=
  ∑ u∈(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).roots.toFinset,
    crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u

set_option maxHeartbeats 1350000 in
theorem exists_crossoverArcRestrictionTrace_local_branches
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) (f : ℂ→ℂ) :
    let p (z : ℂ × ℂ) := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
    let R := (p (s,σ)).roots.toFinset
    (p (s,σ)).Separable →
    (∀ᶠ z in 𝓝 (s,σ), p z≠0 ∧ (p z).natDegree≤(p (s,σ)).natDegree) →
    ∃ (u w : R→ℂ→ℂ), (∀ i, AnalyticAt ℂ (u i) s ∧ AnalyticAt ℂ (w i) s) ∧
      (∀ᶠ t in 𝓝 s,
        crossoverArcRestrictionTrace U V A H η ε σ f t=∑ i, w i t*f (u i t)) := by
  intro p R hSep hDegree
  obtain ⟨e,hE,hA,hEnum⟩ := exists_analytic_crossoverArcRestrictionPencil_rootEnumeration
    U V hVU A H η ε (s,σ) hSep hDegree
  let u (i : R) (t : ℂ) := e i (t,σ)
  let w (i : R) (t : ℂ) := deriv (fun v ↦ e i (t,v)) σ
  refine ⟨u,w,fun i ↦ analyticAt_crossoverArcRoot_slice_and_velocity (hA i),?_⟩
  have hNhd : ∀ᶠ z in 𝓝 (s,σ), ∀ i : R, AnalyticAt ℂ (e i) z :=
    Filter.eventually_all.mpr fun i ↦ (hA i).eventually_analyticAt
  have hEval : ∀ᶠ z in 𝓝 (s,σ), ∀ i : R, (p z).eval (e i z)=0 := by
    filter_upwards [hEnum] with z hz
    intro i
    have hi : e i z∈(p z).roots.toFinset := by
      rw [hz.2.2]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
  have hChart : ∀ᶠ z in 𝓝 (s,σ),
      ∀ i : R, deriv (fun v ↦ e i (z.1,v)) z.2=
        crossoverArcRestrictionRootWeight U V A H η ε z.1 z.2 (e i z) := by
    filter_upwards [hEnum,hDegree,hNhd,hEval,hEval.eventually_nhds] with z hz hd hAn hr hrN
    intro i
    have hs : (p z).Separable :=
      (Polynomial.nodup_roots_iff_of_splits hd.1 (IsAlgClosed.splits _)).1 hz.1
    exact deriv_crossoverArcRestrictionRootBranch_sigma_eq_weight U V hVU A H η ε z.1 z.2 (e i)
      (hAn i) (hrN.mono fun _ h ↦ h i) (eval_derivative_ne_zero_of_root_separable hs (hr i))
  have hSlice : Tendsto (fun t : ℂ ↦ (t,σ)) (𝓝 s) (𝓝 (s,σ)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [hSlice.eventually hEnum,hSlice.eventually hChart] with t ht hv
  unfold crossoverArcRestrictionTrace
  change (∑ x∈(p (t,σ)).roots.toFinset,
    crossoverArcRestrictionRootWeight U V A H η ε t σ x*f x)=∑ i, w i t*f (u i t)
  rw [ht.2.2,Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ x*f (u i t)) (hv i).symm
  · exact fun _ _ _ _ h ↦ ht.2.1 h

theorem contDiffAt_crossoverArcRestrictionTrace
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) {f : ℂ→ℂ}
    (hf : ContDiff ℝ 1 f)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable)
    (hDegree : ∀ᶠ z in 𝓝 (s,σ),
      let p := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
      p≠0 ∧ p.natDegree≤(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).natDegree) :
    ContDiffAt ℝ 1 (crossoverArcRestrictionTrace U V A H η ε σ f) s := by
  obtain ⟨u,w,ha,hTrace⟩ := exists_crossoverArcRestrictionTrace_local_branches
    U V hVU A H η ε s σ f hSep hDegree
  let R := (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).roots.toFinset
  have hS : ContDiffAt ℝ 1 (fun t ↦ ∑ i : R, w i t*f (u i t)) s := by
    apply ContDiffAt.sum
    intro i _
    have hu : ContDiffAt ℝ 1 (u i) s := ((ha i).1.restrictScalars (𝕜:=ℝ)).contDiffAt
    have hw : ContDiffAt ℝ 1 (w i) s := ((ha i).2.restrictScalars (𝕜:=ℝ)).contDiffAt
    exact hw.mul (hf.contDiffAt.comp s hu)
  exact hS.congr_of_eventuallyEq hTrace

theorem contDiffAt_crossoverArcRestrictionTrace_of_full_degree
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) {f : ℂ→ℂ}
    (hf : ContDiff ℝ 1 f) (hs : s≠1) (hε : ε≠0) (hη : ∀ i∉V, η i=0)
    (hU : (A.submatrix (Subtype.val : (Uᶜ : Finset I)→I) Subtype.val).det≠0)
    (hV : (A.submatrix (Subtype.val : (Vᶜ : Finset I)→I) Subtype.val).det≠0)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable) :
    ContDiffAt ℝ 1 (crossoverArcRestrictionTrace U V A H η ε σ f) s := by
  apply contDiffAt_crossoverArcRestrictionTrace U V hVU A H η ε s σ hf hSep
  have hDegree := crossoverArcRestrictionPencilPolynomial_nonzero_degree U V hVU A H η hη hε hU hV
  have h₀ := (hDegree s σ).2
  rw [ite_eq_right hs] at h₀
  filter_upwards with z
  refine ⟨(hDegree z.1 z.2).1,?_⟩
  rw [(hDegree z.1 z.2).2,h₀]
  split_ifs <;> first | exact Finset.card_le_card hVU | exact le_rfl

end NHBandPoisson
