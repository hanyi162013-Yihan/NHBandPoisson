module

public import NHBandPoisson.CrossoverArcRestrictionCanonicalTrace

/-! A compactly supported trace persists through the degree drop.
The local simple branches cover every root in the test support,
even when additional roots escape to infinity. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Set MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem analyticAt_derivative_eval_crossoverArcRestrictionPencilPolynomial
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε : ℂ)
    (x : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦
      (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).derivative.eval z.2) x := by
  let F (z : (ℂ × ℂ) × ℂ) :=
    (crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2).eval z.2
  let E := ContinuousLinearMap.apply ℂ ℂ ((0:ℂ × ℂ),(1:ℂ))
  have hF (z : (ℂ × ℂ) × ℂ) : AnalyticAt ℂ F z :=
    analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε z
  refine ((E.analyticAt _).comp (hF x).fderiv).congr (Eventually.of_forall fun z ↦ ?_)
  let p := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1.1 z.1.2
  have hP : HasFDerivAt (fun w : ℂ ↦ (z.1,w)) (ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) z.2 :=
    (hasFDerivAt_const (𝕜:=ℂ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hD : HasDerivAt (fun w ↦ p.eval w) ((fderiv ℂ F z) (0,1)) z.2 := by
    convert ((hF z).differentiableAt.hasFDerivAt.comp z.2 hP).hasDerivAt using 1
    · rfl
    · simp
  exact hD.unique (p.hasDerivAt z.2)

private theorem eventually_forall_of_compact_near_product {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] {z : Z} {K : Set X} (hK : IsCompact K)
    {P : Z × X → Prop} (hN : ∀ x∈K, ∀ᶠ y in 𝓝 (z,x), P y) :
    ∀ᶠ y in 𝓝 z, ∀ x∈K, P (y,x) := by
  have hT : {y | P y}∈𝓝ˢ ({z} ×ˢ K) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ha' : a=z := ha
    subst a
    exact hN b hb
  rw [isCompact_singleton.nhdsSet_prod_eq hK,nhdsSet_singleton,Filter.mem_prod_iff] at hT
  obtain ⟨A,hA,B,hB,hSub⟩ := hT
  rw [mem_nhdsSet_iff_forall] at hB
  filter_upwards [hA] with a ha
  intro b hb
  exact hSub ⟨ha,mem_of_mem_nhds (hB b hb)⟩

set_option maxHeartbeats 1500000 in
theorem exists_crossoverArcRestrictionTrace_compact_local_branches
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ)
    {f : ℂ→ℂ} (hf : HasCompactSupport f) :
    let p (z : ℂ × ℂ) := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
    let R := (p (s,σ)).roots.toFinset
    (p (s,σ)).Separable →
    ∃ (u w : R→ℂ→ℂ), (∀ i, AnalyticAt ℂ (u i) s ∧ AnalyticAt ℂ (w i) s) ∧
      (∀ᶠ t in 𝓝 s,
        crossoverArcRestrictionTrace U V A H η ε σ f t=∑ i, w i t*f (u i t)) := by
  intro p R hSep
  let z₀ : ℂ × ℂ := (s,σ)
  have hAnal (x : (ℂ × ℂ) × ℂ) :
      AnalyticAt ℂ (fun y : (ℂ × ℂ) × ℂ ↦ (p y.1).eval y.2) x :=
    analyticAt_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε x
  obtain ⟨v,hv⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hSep.ne_zero).exists
  have hvC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (p z).eval v) z₀ :=
    (hAnal (z₀,v)).fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hNZ : ∀ᶠ z in 𝓝 z₀, p z≠0 :=
    (hvC.continuousAt.eventually_ne hv).mono fun z hz h ↦ hz (by simp [h])
  have hData (i : R) :
      ∃ e : (ℂ × ℂ)→ℂ, e z₀=i.val ∧ AnalyticAt ℂ e z₀ ∧
        (∀ᶠ z in 𝓝 z₀, (p z).eval (e z)=0) ∧
        (∀ᶠ y in 𝓝 (z₀,i.val), (p y.1).eval y.2=0 ↔ e y.1=y.2) := by
    have hi : (p z₀).eval i.val=0 :=
      (Polynomial.mem_roots hSep.ne_zero).1 (Multiset.mem_toFinset.mp i.property)
    exact exists_analytic_crossoverArcRestrictionPencil_rootBranch U V hVU A H η ε s σ i.val hi
      (eval_derivative_ne_zero_of_root_separable hSep hi)
  choose e he hA hR hUnique using hData
  let u (i : R) (t : ℂ) := e i (t,σ)
  let w (i : R) (t : ℂ) := deriv (fun v ↦ e i (t,v)) σ
  refine ⟨u,w,fun i ↦ analyticAt_crossoverArcRoot_slice_and_velocity (hA i),?_⟩
  have hInjective : ∀ᶠ z in 𝓝 z₀, Function.Injective (fun i ↦ e i z) := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ ↦ hij
    · have hNe : e i z₀-e j z₀≠0 := by
        rw [he i,he j]
        exact sub_ne_zero.mpr (fun h ↦ hij (Subtype.ext h))
      refine (((hA i).continuousAt.sub (hA j).continuousAt).eventually_ne hNe).mono ?_
      intro z hz hh
      exact (hz (sub_eq_zero.mpr hh)).elim
  have hCover : ∀ᶠ z in 𝓝 z₀, ∀ x∈tsupport f, (p z).eval x=0 → ∃ i : R, e i z=x := by
    apply eventually_forall_of_compact_near_product (z:=z₀)
      (P:=fun y : (ℂ × ℂ) × ℂ ↦ (p y.1).eval y.2=0 → ∃ i : R, e i y.1=y.2) hf
    intro x _
    by_cases h : (p z₀).eval x=0
    · let i : R := ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSep.ne_zero).2 h)⟩
      exact (hUnique i).mono fun z hz hroot ↦ ⟨i,hz.1 hroot⟩
    · exact ((hAnal (z₀,x)).continuousAt.eventually_ne h).mono
        (fun _ hz hroot ↦ (hz hroot).elim)
  have hD (i : R) : ∀ᶠ z in 𝓝 z₀, (p z).derivative.eval (e i z)≠0 := by
    have hBase : (p z₀).derivative.eval (e i z₀)≠0 :=
      eval_derivative_ne_zero_of_root_separable hSep (hR i).self_of_nhds
    have hF : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (p z).derivative.eval (e i z)) z₀ :=
      (analyticAt_derivative_eval_crossoverArcRestrictionPencilPolynomial U V hVU A H η ε
        (z₀,e i z₀)).fun_comp_of_eq (analyticAt_id.prod (hA i)) rfl
    exact hF.continuousAt.eventually_ne hBase
  have hChart (i : R) : ∀ᶠ z in 𝓝 z₀, deriv (fun v ↦ e i (z.1,v)) z.2=
      crossoverArcRestrictionRootWeight U V A H η ε z.1 z.2 (e i z) := by
    filter_upwards [(hA i).eventually_analyticAt,(hR i).eventually_nhds,hD i] with z hAn hNear hd
    exact deriv_crossoverArcRestrictionRootBranch_sigma_eq_weight U V hVU A H η ε z.1 z.2
      (e i) hAn hNear hd
  have hSlice : Tendsto (fun t : ℂ ↦ (t,σ)) (𝓝 s) (𝓝 z₀) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [hSlice.eventually hNZ,hSlice.eventually hCover,hSlice.eventually hInjective,
    hSlice.eventually (Filter.eventually_all.mpr hR),hSlice.eventually (Filter.eventually_all.mpr hChart)]
    with t hn hc hi hr hw
  let X := Finset.univ.image (fun i : R ↦ e i (t,σ))
  let Z := (p (t,σ)).roots.toFinset
  let G (x : ℂ) := crossoverArcRestrictionRootWeight U V A H η ε t σ x*f x
  have hSub : X⊆Z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).2 (hr i))
  have hZero (x : ℂ) (hx : x∈Z) (hX : x∉X) : G x=0 := by
    have hK : x∉tsupport f := by
      intro hK
      obtain ⟨i,hi⟩ := hc x hK (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
      exact hX (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    have h : f x=0 := by
      by_contra h
      exact hK (subset_tsupport f h)
    simp only [G,h,mul_zero]
  change (∑ x∈Z, G x)=∑ i, w i t*f (u i t)
  rw [← Finset.sum_subset hSub hZero]
  unfold X
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ a*f (u i t)) (hw i).symm
  · exact fun _ _ _ _ hh ↦ hi hh

theorem contDiffAt_crossoverArcRestrictionTrace_compact
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) {f : ℂ→ℂ}
    (hf : ContDiff ℝ 1 f) (hCompact : HasCompactSupport f)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable) :
    ContDiffAt ℝ 1 (crossoverArcRestrictionTrace U V A H η ε σ f) s := by
  obtain ⟨u,w,hA,hTrace⟩ := exists_crossoverArcRestrictionTrace_compact_local_branches
    U V hVU A H η ε s σ hCompact hSep
  let R := (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).roots.toFinset
  have hS : ContDiffAt ℝ 1 (fun t ↦ ∑ i : R, w i t*f (u i t)) s := by
    apply ContDiffAt.sum
    intro i _
    have hu : ContDiffAt ℝ 1 (u i) s := ((hA i).1.restrictScalars (𝕜:=ℝ)).contDiffAt
    have hw : ContDiffAt ℝ 1 (w i) s := ((hA i).2.restrictScalars (𝕜:=ℝ)).contDiffAt
    exact hw.mul (hf.contDiffAt.comp s hu)
  exact hS.congr_of_eventuallyEq hTrace

theorem ae_contDiffAt_crossoverArcRestrictionTrace_at_one {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ)
    {ε : ℂ} (hε : ε≠0) (σ : ℂ) {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f)
    (hCompact : HasCompactSupport f) :
    ∀ᵐ A ∂matrixLaw W l,
      ContDiffAt ℝ 1 (crossoverArcRestrictionTrace U V A H η ε σ f) (1:ℂ) :=
  (ae_crossoverArcRestrictionPencilPolynomial_separable hW U V hVU H η hε 1 σ).mono
    fun A hSep ↦ contDiffAt_crossoverArcRestrictionTrace_compact
      U V hVU A H η ε 1 σ hf hCompact hSep

end NHBandPoisson
