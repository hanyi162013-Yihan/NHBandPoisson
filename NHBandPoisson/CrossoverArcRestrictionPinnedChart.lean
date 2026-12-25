module

public import NHBandPoisson.CrossoverArcRestrictionAffineDiagonal
public import NHBandPoisson.CrossoverArcAffineGaussianMoment
public import NHBandPoisson.PinDiagonalChartDerivative

/-! Exact Gaussian coarea in one diagonal coordinate of the
restriction pencil, with the other entries retained as parameters. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem continuous_crossoverArcRestriction_fixedParameters_rootData
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ : ℂ) :
    Continuous (fun x : M × ℂ ↦
      (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε s σ).eval x.2) ∧
    Continuous (fun x : M × ℂ ↦
      (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε s σ).derivative.eval x.2) ∧
    ∀ i : I,Continuous (fun x : M × ℂ ↦
      (principalMinor (crossoverArcRestrictionMatrix U V x.1 H η ε s σ x.2) i).det) := by
  let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let F (x : M × ℂ) := (p x.1).eval x.2
  have hA (z : M × ℂ) : AnalyticAt ℂ F z := by
    let τ (x : M × ℂ) : ℂ × (M × (ℂ × ℂ)) := (x.2,(x.1,(s,σ)))
    have hτ : AnalyticAt ℂ τ z :=
      ((ContinuousLinearMap.snd ℂ M ℂ).analyticAt z).prod
        (((ContinuousLinearMap.fst ℂ M ℂ).analyticAt z).prod analyticAt_const)
    exact (analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε (τ z)).comp hτ
  have hC := continuous_iff_continuousAt.mpr (fun z ↦ (hA z).continuousAt)
  refine ⟨hC,?_,?_⟩
  · have hF : ContDiff ℂ 1 F := contDiff_iff_contDiffAt.mpr (fun z ↦ (hA z).contDiffAt)
    have hD : Continuous (fun z : M × ℂ ↦ fderiv ℂ F z (0,1)) :=
      (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hEq (z : M × ℂ) : fderiv ℂ F z (0,1)=(p z.1).derivative.eval z.2 := by
      have hPair := (hasFDerivAt_const (𝕜:=ℂ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have hLine : HasDerivAt (fun u : ℂ ↦ (p z.1).eval u) (fderiv ℂ F z (0,1)) z.2 := by
        have hF' : HasFDerivAt F (fderiv ℂ F z) z := (hA z).differentiableAt.hasFDerivAt
        have h := (hF'.comp z.2 hPair).hasDerivAt
        change HasDerivAt (fun u : ℂ ↦ (p z.1).eval u) (fderiv ℂ F z (0,1)) z.2 at h
        exact h
      exact hLine.unique ((p z.1).hasDerivAt z.2)
    simpa only [hEq] using hD
  · intro i
    have hMap : Continuous (fun x : M × ℂ ↦ (addPinDiagonal x.1 i 1,x.2)) :=
      ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have hEq (x : M × ℂ) : (principalMinor (crossoverArcRestrictionMatrix U V x.1 H η ε s σ x.2) i).det=
        F (addPinDiagonal x.1 i 1,x.2)-F x := by
      unfold F p
      rw [eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU]
      simp
    have he := (hC.comp hMap).sub hC
    change Continuous (fun x : M × ℂ ↦ F (addPinDiagonal x.1 i 1,x.2)-F x) at he
    simpa only [← hEq] using he

def crossoverArcRestrictionPinnedDiagonal (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ u : ℂ) (i : I) : ℂ :=
  -(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u/
    (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det

theorem measurable_crossoverArcRestriction_pinChartSum
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ : ℂ) (i : I)
    (g : M × ℂ→ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun A : M ↦ ∑' u : crossoverArcSimpleRoots
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
      if (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det≠0 then g (A,u) else 0) := by
  let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let c (A : M) (u : ℂ) := (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det
  have hp (z : ℂ × M) : AnalyticAt ℂ (fun x : ℂ × M ↦ (p x.2).eval x.1) z := by
    let τ (x : ℂ × M) : ℂ × (M × (ℂ × ℂ)) := (x.1,(x.2,(s,σ)))
    have hτ : AnalyticAt ℂ τ z :=
      ((ContinuousLinearMap.fst ℂ ℂ M).analyticAt z).prod
        (((ContinuousLinearMap.snd ℂ ℂ M).analyticAt z).prod analyticAt_const)
    exact (analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε (τ z)).comp hτ
  have hCof := (continuous_crossoverArcRestriction_fixedParameters_rootData U V hVU H η ε s σ).2.2 i
  have hcM : Measurable (fun x : ℂ × M ↦ c x.2 x.1) :=
    hCof.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hMark : Measurable (fun x : ℂ × M ↦ if c x.2 x.1≠0 then g (x.2,x.1) else 0) := by
    have hS : MeasurableSet {x : ℂ × M | c x.2 x.1≠0} :=
      (measurableSet_eq_fun hcM (measurable_const (a:=(0:ℂ)))).compl
    exact Measurable.ite hS (hg.comp (measurable_snd.prodMk measurable_fst)) measurable_const
  have hBorel : BorelSpace M := inferInstance
  exact @measurable_crossoverArcSimpleRootSum M _ _ _ _ _ _ hBorel p hp _ hMark

set_option maxHeartbeats 3400000 in
theorem lintegral_crossoverArcRestriction_pinChart
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ : ℂ)
    (i : I) (g : M × ℂ→ℝ≥0∞) (hg : Measurable g) :
    let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    let c (A : M) (u : ℂ) := (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det
    let j := crossoverArcDiagonalCoordinate i
    let A₀ (y : RowOffPin j→ℂ) := assemble (insertPinnedRow j (y,0))
    let γ := ((6*(W:ℝ≥0))⁻¹)
    let ν := Measure.pi (fun _ : RowOffPin j ↦ entryLaw W)
    let d (y : RowOffPin j→ℂ) (u : ℂ) := crossoverArcRestrictionPinnedDiagonal U V (A₀ y) H η ε s σ u i
    let A₁ (y : RowOffPin j→ℂ) (u : ℂ) := addPinDiagonal (A₀ y) i (d y u)
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (p A),if c A u≠0 then g (A,u) else 0) ∂matrixLaw W l)=
      ∫⁻ u,∫⁻ y,(circularGaussianDensity γ (d y u)*
        (ENNReal.ofReal (‖(p (A₁ y u)).derivative.eval u/c (A₀ y) u‖^2)*g (A₁ y u,u))) ∂ν := by
  intro p c j A₀ γ ν d A₁
  obtain ⟨hEval,hDer,hCof⟩ := continuous_crossoverArcRestriction_fixedParameters_rootData U V hVU H η ε s σ
  let R (A : M) := ∑' u : crossoverArcSimpleRoots (p A),if c A u≠0 then g (A,u) else 0
  have hR : Measurable R := measurable_crossoverArcRestriction_pinChartSum U V hVU H η ε s σ i g hg
  have hγ : 0<γ := by
    have hW' : (0:ℝ≥0)<W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hAdd (A : M) (t u : ℂ) : c (addPinDiagonal A i t) u=c A u := by
    dsimp only [c]
    rw [crossoverArcRestrictionMatrix_addPinDiagonal,principalMinor_addPinDiagonal]
  let K (x : (RowOffPin j→ℂ) × ℂ) :=
    circularGaussianDensity γ (d x.1 x.2)*
      (ENNReal.ofReal (‖(p (A₁ x.1 x.2)).derivative.eval x.2/c (A₀ x.1) x.2‖^2)*g (A₁ x.1 x.2,x.2))
  have hBase : Continuous A₀ := (continuous_assemble W l).comp
    ((continuous_insertPinnedRow j).comp (continuous_id.prodMk continuous_const))
  have hBasePair : Measurable (fun x : (RowOffPin j→ℂ) × ℂ ↦ (A₀ x.1,x.2)) :=
    (hBase.measurable.comp measurable_fst).prodMk measurable_snd
  have hDm : Measurable (fun x : (RowOffPin j→ℂ) × ℂ ↦ d x.1 x.2) :=
    (hEval.measurable.comp hBasePair).neg.div ((hCof i).measurable.comp hBasePair)
  have hA₁ : Measurable (fun x : (RowOffPin j→ℂ) × ℂ ↦ A₁ x.1 x.2) := by
    have hT : Continuous (fun t : ℂ ↦ Matrix.single i i t : ℂ→M) := by
      rw [show (fun t : ℂ ↦ Matrix.single i i t : ℂ→M)=addPinDiagonal (0:M) i from
        funext (fun t ↦ by simp [addPinDiagonal])]
      exact continuous_addPinDiagonal (0:M) i
    have hC : Continuous (fun x : M × ℂ ↦ addPinDiagonal x.1 i x.2) :=
      continuous_fst.add (hT.comp continuous_snd)
    exact hC.measurable.comp ((hBase.measurable.comp measurable_fst).prodMk hDm)
  have hA₁Pair : Measurable (fun x : (RowOffPin j→ℂ) × ℂ ↦ (A₁ x.1 x.2,x.2)) :=
    hA₁.prodMk measurable_snd
  have hK : Measurable K := ((measurable_circularGaussianDensity γ).comp hDm).mul
    (((((hDer.measurable.comp hA₁Pair).div ((hCof i).measurable.comp hBasePair)).norm.pow_const 2).ennreal_ofReal).mul
      (hg.comp hA₁Pair))
  have hFiber (y : RowOffPin j→ℂ) :
      (∫⁻ t,R (addPinDiagonal (A₀ y) i t) ∂entryLaw W)=∫⁻ u,K (y,u) := by
    let A (t : ℂ) := addPinDiagonal (A₀ y) i t
    let a (u : ℂ) := c (A₀ y) u
    let b (u : ℂ) := (p (A₀ y)).eval u
    let U₀ := (univ:Set ℂ)
    let L (t : ℂ) := {u : ℂ | u∈U₀ ∧ a u≠0 ∧ t*a u+b u=0 ∧ t*deriv a u+deriv b u≠0}
    let F (x : ℂ × ℂ) := g (A x.1,x.2)
    have hF : Measurable F := hg.comp
      (((continuous_addPinDiagonal (A₀ y) i).measurable.comp measurable_fst).prodMk measurable_snd)
    have ha : AnalyticOnNhd ℂ a univ :=
      analyticOnNhd_crossoverArcRestriction_diagonalMinor U V hVU (A₀ y) H η ε s σ i
    have hb : AnalyticOnNhd ℂ b univ := AnalyticOnNhd.eval_polynomial _
    have hv (t u : ℂ) : (p (A t)).eval u=t*a u+b u :=
      eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU (A₀ y) H η ε s σ u i t
    have hd (t u : ℂ) : (p (A t)).derivative.eval u=t*deriv a u+deriv b u := by
      rw [show deriv b u=(p (A₀ y)).derivative.eval u from ((p (A₀ y)).hasDerivAt u).deriv]
      exact derivative_eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU (A₀ y) H η ε s σ u i t
    have hEq (t : ℂ) : R (A t)=∑' u : L t,F (t,u) := by
      let G (u : ℂ) := F (t,u)
      let G₀ (u : ℂ) := if c (A t) u≠0 then G u else 0
      change (∑' u : crossoverArcSimpleRoots (p (A t)),G₀ u)=∑' u : L t,G u
      rw [tsum_subtype _ G₀,tsum_subtype _ G]
      apply tsum_congr
      intro u
      by_cases hu : u∈crossoverArcSimpleRoots (p (A t))
      · rw [indicator_of_mem hu]
        by_cases h0 : a u≠0
        · have hL : u∈L t := ⟨mem_univ _,h0,(hv t u) ▸ hu.1,(hd t u) ▸ hu.2⟩
          unfold G₀
          rw [indicator_of_mem hL,ite_eq_left (by simpa only [A,hAdd] using h0)]
        · have hL : u∉L t := fun h ↦ h0 h.2.1
          unfold G₀
          rw [indicator_of_notMem hL,ite_eq_right (by simpa only [A,hAdd] using h0)]
      · have hL : u∉L t := fun h ↦ hu ⟨(hv t u).trans h.2.2.1,(hd t u).symm ▸ h.2.2.2⟩
        rw [indicator_of_notMem hu,indicator_of_notMem hL]
    change (∫⁻ t,R (A t) ∂entryLaw W)=_
    simp_rw [hEq,entryLaw_eq_circularGaussian]
    rw [lintegral_crossoverArc_weighted_affine_gaussian_root_area ha hb MeasurableSet.univ F hF hγ]
    have hSet : U₀∩{u | a u≠0}={u | a u≠0} := Set.univ_inter _
    have hNonzero : MeasurableSet {u : ℂ | a u≠0} :=
      (measurableSet_eq_fun (continuousOn_univ.mp ha.continuousOn).measurable
        (measurable_const (a:=(0:ℂ)))).compl
    rw [hSet,← lintegral_indicator hNonzero]
    apply lintegral_congr
    intro u
    have ht : -b u/a u=d y u := rfl
    by_cases hu : u∈{u | a u≠0}
    · rw [indicator_of_mem hu]
      change circularGaussianDensity γ (-b u/a u)*
        (ENNReal.ofReal (‖((-b u/a u)*deriv a u+deriv b u)/a u‖^2)*F (-b u/a u,u))=_
      rw [ht,← hd]
    · rw [indicator_of_notMem hu]
      have ha0 : c (A₀ y) u=0 := not_ne_iff.mp hu
      unfold K
      rw [ha0,div_zero,norm_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,zero_mul,mul_zero]
  change (∫⁻ A,R A ∂matrixLaw W l)=_
  rw [lintegral_matrixLaw_crossoverArc_pinDiagonal i R hR]
  change (∫⁻ y,(∫⁻ t,R (addPinDiagonal (A₀ y) i t) ∂entryLaw W) ∂ν)=_
  exact (lintegral_congr hFiber).trans (lintegral_lintegral_swap hK.aemeasurable)

end NHBandPoisson
