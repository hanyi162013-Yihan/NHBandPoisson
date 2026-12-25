module

public import NHBandPoisson.CrossoverArcRestrictionRootMomentBounds

/-! The canonical velocity marks and their simple-root sums are
Borel in the matrix and in the interpolation parameter. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "Q" => ℂ × (Matrix I I ℂ × (ℂ × ℂ))

theorem analyticAt_eval_crossoverArcRestrictionPencil_joint
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε : ℂ) (z : Q) :
    AnalyticAt ℂ (fun x : Q ↦
      (crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε x.2.2.1 x.2.2.2).eval x.1) z := by
  simp only [eval_crossoverArcRestrictionPencilPolynomial U V hVU,Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro π _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let L := ContinuousLinearMap.snd ℂ ℂ (M × (ℂ × ℂ))
  let R := (ContinuousLinearMap.snd ℂ M (ℂ × ℂ)).comp L
  have hs : AnalyticAt ℂ (fun x : Q ↦ x.2.2.1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp R).analyticAt z
  have hσ : AnalyticAt ℂ (fun x : Q ↦ x.2.2.2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp R).analyticAt z
  have hu : AnalyticAt ℂ (fun x : Q ↦ x.1) z :=
    (ContinuousLinearMap.fst ℂ ℂ (M × (ℂ × ℂ))).analyticAt z
  have hA : AnalyticAt ℂ (fun x : Q ↦ x.2.1 (π i) i) z :=
    ((ContinuousLinearMap.proj (R:=ℂ) i).comp ((ContinuousLinearMap.proj (R:=ℂ) (π i)).comp
      ((ContinuousLinearMap.fst ℂ M (ℂ × ℂ)).comp L))).analyticAt z
  by_cases hπ : π i=i
  · have hG : AnalyticAt ℂ (fun x : Q ↦ crossoverArcRestrictionWeight U V x.2.2.1 i) z := by
      by_cases hi : i∈U <;> by_cases hj : i∈V <;>
        simp only [crossoverArcRestrictionWeight,hi,hj,ite_true,ite_false]
      · exact analyticAt_const
      · exact analyticAt_const.sub hs
      · exact analyticAt_const
      · exact analyticAt_const
    have h : AnalyticAt ℂ (fun x : Q ↦
        (H i-x.1)*crossoverArcRestrictionWeight U V x.2.2.1 i+x.2.2.2*η i) z :=
      ((analyticAt_const.sub hu).mul hG).add (hσ.mul analyticAt_const)
    convert hA.add ((analyticAt_const (v:=ε)).mul h) using 1
    funext x
    simp [crossoverArcRestrictionMatrix,hπ]
  · simpa only [crossoverArcRestrictionMatrix,Matrix.add_apply,Matrix.diagonal_apply_ne _ hπ,add_zero] using hA

set_option maxHeartbeats 1450000 in
theorem measurable_crossoverArcRestriction_joint_rootVelocities
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε : ℂ) :
    Measurable (fun x : Q ↦ crossoverArcRestrictionRootWeight U V x.2.1 H η ε x.2.2.1 x.2.2.2 x.1) ∧
    Measurable (fun x : Q ↦ crossoverArcRestrictionInterpolationVelocity U V x.2.1 H η ε x.2.2.1 x.2.2.2 x.1) := by
  let F (x : Q) := (crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε x.2.2.1 x.2.2.2).eval x.1
  have hF (x : Q) : AnalyticAt ℂ F x := analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε x
  have hD : Continuous (fderiv ℂ F) :=
    (contDiff_iff_contDiffAt.mpr (fun x ↦ (hF x).contDiffAt) : ContDiff ℂ 1 F).continuous_fderiv one_ne_zero
  let D (v x : Q) := fderiv ℂ F x v
  have hCont (v : Q) : Continuous (D v) := hD.clm_apply continuous_const
  have hU (x : Q) : D (1,0) x=
      (crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε x.2.2.1 x.2.2.2).derivative.eval x.1 := by
    have hPair := (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const (𝕜:=ℂ) x.2 x.1)
    have h := ((hF x).differentiableAt.hasFDerivAt.comp x.1 hPair).hasDerivAt
    exact h.unique ((crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε x.2.2.1 x.2.2.2).hasDerivAt x.1)
  have hS (x : Q) : D (0,(0,(1,0))) x=
      deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε t x.2.2.2).eval x.1) x.2.2.1 := by
    have hPair := (hasFDerivAt_id x.2.2.1).prodMk (hasFDerivAt_const (𝕜:=ℂ) x.2.2.2 x.2.2.1)
    have hIn := (hasFDerivAt_const (𝕜:=ℂ) x.1 x.2.2.1).prodMk
      ((hasFDerivAt_const (𝕜:=ℂ) x.2.1 x.2.2.1).prodMk hPair)
    exact ((hF x).differentiableAt.hasFDerivAt.comp x.2.2.1 hIn).hasDerivAt.deriv.symm
  have hSigma (x : Q) : D (0,(0,(0,1))) x=
      deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V x.2.1 H η ε x.2.2.1 t).eval x.1) x.2.2.2 := by
    have hPair := (hasFDerivAt_const (𝕜:=ℂ) x.2.2.1 x.2.2.2).prodMk (hasFDerivAt_id x.2.2.2)
    have hIn := (hasFDerivAt_const (𝕜:=ℂ) x.1 x.2.2.2).prodMk
      ((hasFDerivAt_const (𝕜:=ℂ) x.2.1 x.2.2.2).prodMk hPair)
    exact ((hF x).differentiableAt.hasFDerivAt.comp x.2.2.2 hIn).hasDerivAt.deriv.symm
  constructor
  · have hM : Measurable (fun x : Q ↦ -D (0,(0,(0,1))) x/D (1,0) x) :=
      (hCont (0,(0,(0,1)))).measurable.neg.div (hCont (1,0)).measurable
    simpa only [crossoverArcRestrictionRootWeight,hU,hSigma] using hM
  · have hM : Measurable (fun x : Q ↦ -D (0,(0,(1,0))) x/D (1,0) x) :=
      (hCont (0,(0,(1,0)))).measurable.neg.div (hCont (1,0)).measurable
    simpa only [crossoverArcRestrictionInterpolationVelocity,hU,hS] using hM

set_option maxHeartbeats 1450000 in
theorem measurable_crossoverArcRestriction_joint_rootMomentSums
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε σ : ℂ) {f : ℂ→ℂ}
    (hf : ContDiff ℝ 1 f) :
    Measurable (fun x : M × ℂ ↦ ∑' u : crossoverArcSimpleRoots
      (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ),
        crossoverArcRestrictionRootSquareMark U V x.1 H η ε x.2 σ f u) ∧
    Measurable (fun x : M × ℂ ↦ ∑' u : crossoverArcSimpleRoots
      (crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ),
        crossoverArcRestrictionRootVelocityMark U V x.1 H η ε x.2 σ f u) := by
  let P := M × ℂ
  let p (x : P) := crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ
  let T (z : ℂ × P) : Q := (z.1,(z.2.1,(z.2.2,σ)))
  have hT (z : ℂ × P) : AnalyticAt ℂ T z := by
    have h1 : AnalyticAt ℂ (fun x : ℂ × P ↦ x.1) z := (ContinuousLinearMap.fst ℂ ℂ P).analyticAt _
    have h2 : AnalyticAt ℂ (fun x : ℂ × P ↦ x.2.1) z :=
      ((ContinuousLinearMap.fst ℂ M ℂ).comp (ContinuousLinearMap.snd ℂ ℂ P)).analyticAt _
    have h3 : AnalyticAt ℂ (fun x : ℂ × P ↦ x.2.2) z :=
      ((ContinuousLinearMap.snd ℂ M ℂ).comp (ContinuousLinearMap.snd ℂ ℂ P)).analyticAt _
    exact h1.prod (h2.prod (h3.prod analyticAt_const))
  have hp (z : ℂ × P) : AnalyticAt ℂ (fun x : ℂ × P ↦ (p x.2).eval x.1) z :=
    (analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε (T z)).comp (hT z)
  have hTm : Measurable T := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  obtain ⟨hW,hV⟩ := measurable_crossoverArcRestriction_joint_rootVelocities U V hVU H η ε
  have h1 : Measurable (fun z : ℂ × P ↦ crossoverArcRestrictionRootSquareMark U V z.2.1
      H η ε z.2.2 σ f z.1) := by
    unfold crossoverArcRestrictionRootSquareMark
    exact (((hW.comp hTm).mul (hf.continuous.measurable.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal
  have h2 : Measurable (fun z : ℂ × P ↦ crossoverArcRestrictionRootVelocityMark U V z.2.1
      H η ε z.2.2 σ f z.1) := by
    unfold crossoverArcRestrictionRootVelocityMark
    have hStar := Complex.continuous_conj.measurable.comp (hV.comp hTm)
    exact ((((hW.comp hTm).mul hStar).mul
      ((crossoverWirtingerBar_continuous hf).measurable.comp measurable_fst)).norm).ennreal_ofReal
  have hBorel : BorelSpace P := inferInstance
  exact ⟨@measurable_crossoverArcSimpleRootSum P _ _ _ _ _ _ hBorel p hp _ h1,
    @measurable_crossoverArcSimpleRootSum P _ _ _ _ _ _ hBorel p hp _ h2⟩

end NHBandPoisson
