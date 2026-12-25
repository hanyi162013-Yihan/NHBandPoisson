module

public import NHBandPoisson.BandPairPivotAction
public import NHBandPoisson.InvariantJacobian

/-! Implicit differentiation of the two eigenline constraints gives
the pair Jacobian as the product of the two spectral Jacobians. -/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

noncomputable def bandPinnedPairPivotDerivative (q : BandPairPivots G W)
    (i : Site W ℓ) (x : BandPairChartCoordinates q) :
    (BandVector W ℓ × BandVector W ℓ) →ₗ[ℂ] (BandVector W ℓ × BandVector W ℓ) :=
  let E := BandVector W ℓ × BandVector W ℓ
  let F := BandPairFreeRows q
  (LinearMap.fst ℂ E F).comp ((fderiv ℂ (bandPinnedPairChart q i) x).toLinearMap.comp (LinearMap.inl ℂ E F))

noncomputable def bandPinnedPairResidualBlock (q : BandPairPivots G W)
    (i : Site W ℓ) (x : BandPairChartCoordinates q) :
    (BandVector W ℓ × BandVector W ℓ) →ₗ[ℂ] (BandVector W ℓ × BandVector W ℓ) :=
  let A := bandPinnedPairMatrix q i x
  (pinnedResidualJacobianMatrix A i x.1.1).toLin'.prodMap
    (pinnedResidualJacobianMatrix A i x.1.2).toLin'

set_option maxHeartbeats 1800000 in
theorem bandPairPivotAction_comp_pivotDerivative (q : BandPairPivots G W)
    (i : Site W ℓ) (x : BandPairChartCoordinates q)
    (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    (bandPairPivotAction q (pinnedVector i x.1.1) (pinnedVector i x.1.2)).comp
      (bandPinnedPairPivotDerivative q i x) = -bandPinnedPairResidualBlock q i x := by
  let E := BandVector W ℓ × BandVector W ℓ
  let F := BandPairFreeRows q
  let X := E × F
  let A := bandPinnedPairMatrix q i
  let V₁ (y : X) := y.1.1
  let V₂ (y : X) := y.1.2
  let g : X → E := fun y ↦ bandPinnedPairVector i y.1
  have hg : Continuous g := (continuous_bandPinnedPairVector i).comp continuous_fst
  have hU : IsOpen (g ⁻¹' bandPairChartDomain q) := hg.isOpen_preimage _ (isOpen_bandPairChartDomain q)
  have hNear : ∀ᶠ y : X in 𝓝 x, bandPinnedPairVector i y.1∈bandPairChartDomain q :=
    hU.mem_nhds hx
  have hq (r : Site W ℓ) : q r≠bandPairDiagonalLabel G r :=
    (twoRowPivotDet_ne_zero_imp_ne (hx r)).symm
  let T := (bandPairSplitRowsEquiv q hq).symm.toContinuousLinearMap
  let f' := fderiv ℂ (bandPinnedPairChart q i) x
  let A' := (assembleBandPairRowsCLM (G := G)).comp (T.comp f')
  let v₁' : X →L[ℂ] BandVector W ℓ :=
    (ContinuousLinearMap.fst ℂ (BandVector W ℓ) (BandVector W ℓ)).comp (ContinuousLinearMap.fst ℂ E F)
  let v₂' : X →L[ℂ] BandVector W ℓ :=
    (ContinuousLinearMap.snd ℂ (BandVector W ℓ) (BandVector W ℓ)).comp (ContinuousLinearMap.fst ℂ E F)
  have hA : HasFDerivAt A A' x := hasFDerivAt_bandPinnedPairMatrix q i hq x hx
  have hv₁ : HasFDerivAt V₁ v₁' x := v₁'.hasFDerivAt
  have hv₂ : HasFDerivAt V₂ v₂' x := v₂'.hasFDerivAt
  have hRes (y : X) (hy : bandPinnedPairVector i y.1∈bandPairChartDomain q) :
      pinnedResidual (A y) i (V₁ y)=0 ∧ pinnedResidual (A y) i (V₂ y)=0 := by
    obtain ⟨h₁,h₂⟩ := bandPairChartMatrix_eigenlines q (pinnedVector i y.1.1)
      (pinnedVector i y.1.2) (y.1.1 i) (y.1.2 i) y.2 hy
    constructor
    · change (A y) *ᵥ pinnedVector i (V₁ y)-V₁ y i • pinnedVector i (V₁ y)=0
      exact sub_eq_zero.mpr h₁
    · change (A y) *ᵥ pinnedVector i (V₂ y)-V₂ y i • pinnedVector i (V₂ y)=0
      exact sub_eq_zero.mpr h₂
  have hZero₁ : (fun _ : X ↦ (0:BandVector W ℓ)) =ᶠ[𝓝 x] (fun y ↦ pinnedResidual (A y) i (V₁ y)) :=
    hNear.mono (fun y hy ↦ (hRes y hy).1.symm)
  have hZero₂ : (fun _ : X ↦ (0:BandVector W ℓ)) =ᶠ[𝓝 x] (fun y ↦ pinnedResidual (A y) i (V₂ y)) :=
    hNear.mono (fun y hy ↦ (hRes y hy).2.symm)
  have hDer₁ := ((hasFDerivAt_pinnedResidual_comp i hA hv₁).congr_of_eventuallyEq hZero₁).unique
    (hasFDerivAt_const (0:BandVector W ℓ) x)
  have hDer₂ := ((hasFDerivAt_pinnedResidual_comp i hA hv₂).congr_of_eventuallyEq hZero₂).unique
    (hasFDerivAt_const (0:BandVector W ℓ) x)
  apply LinearMap.ext
  intro u
  let p := bandPinnedPairPivotDerivative q i x u
  have hS : f' (u,0) = (p,0) :=
    Prod.ext rfl (bandPinnedPairChart_fderiv_snd q i hx (u,0))
  have hT : T (p,0)=bandPairJoinRows q (p,0) := by
    apply (bandPairSplitRowsEquiv q hq).injective
    change (bandPairSplitRowsEquiv q hq) ((bandPairSplitRowsEquiv q hq).symm (p,0)) =
      bandPairSplitRows q (bandPairJoinRows q (p,0))
    rw [ContinuousLinearEquiv.apply_symm_apply,bandPairSplitRows_joinRows q hq]
  have hA' : A' (u,0)=assembleBandPairRows G (bandPairJoinRows q (p,0)) := by
    change assembleBandPairRows G (T (f' (u,0)))=_
    rw [hS,hT]
  have h₁ := congrArg (fun L : X →L[ℂ] BandVector W ℓ ↦ L (u,0)) hDer₁
  have h₂ := congrArg (fun L : X →L[ℂ] BandVector W ℓ ↦ L (u,0)) hDer₂
  change A' (u,0) *ᵥ pinnedVector i (V₁ x)+(pinnedResidualJacobianMatrix (A x) i (V₁ x)) *ᵥ u.1=0 at h₁
  change A' (u,0) *ᵥ pinnedVector i (V₂ x)+(pinnedResidualJacobianMatrix (A x) i (V₂ x)) *ᵥ u.2=0 at h₂
  rw [hA'] at h₁ h₂
  change bandPairPivotAction q (pinnedVector i x.1.1) (pinnedVector i x.1.2) p=
    -((pinnedResidualJacobianMatrix (A x) i x.1.1)*ᵥ u.1,
      (pinnedResidualJacobianMatrix (A x) i x.1.2)*ᵥ u.2)
  rw [bandPairPivotAction_eq_matrixMulVec q hq]
  exact Prod.ext (eq_neg_of_add_eq_zero_left h₁) (eq_neg_of_add_eq_zero_left h₂)

theorem norm_det_bandPinnedPairChart_fderiv (q : BandPairPivots G W)
    (i : Site W ℓ) (x : BandPairChartCoordinates q)
    (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    let A := bandPinnedPairMatrix q i x
    let v := pinnedVector i x.1.1
    let w := pinnedVector i x.1.2
    ‖LinearMap.det (fderiv ℂ (bandPinnedPairChart q i) x).toLinearMap‖ =
      (‖(pinnedResidualJacobianMatrix A i x.1.1).det‖*
        ‖(pinnedResidualJacobianMatrix A i x.1.2).det‖)/
        ‖∏ r, bandPairChartDet q v w r‖ := by
  intro A v w
  let P := bandPinnedPairPivotDerivative q i x
  let J := bandPinnedPairResidualBlock q i x
  let T := bandPairPivotAction q v w
  have hDet := congrArg LinearMap.det (bandPairPivotAction_comp_pivotDerivative q i x hx)
  change LinearMap.det (T.comp P)=LinearMap.det (-J) at hDet
  rw [LinearMap.det_comp] at hDet
  have hNeg : ‖LinearMap.det (-J)‖=‖LinearMap.det J‖ := by
    rw [← neg_one_smul ℂ J,LinearMap.det_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hNorm := congrArg (fun z : ℂ ↦ ‖z‖) hDet
  rw [hNeg,norm_mul] at hNorm
  have hJ : LinearMap.det J=(pinnedResidualJacobianMatrix A i x.1.1).det*
      (pinnedResidualJacobianMatrix A i x.1.2).det := by
    unfold J bandPinnedPairResidualBlock
    rw [LinearMap.det_prodMap,LinearMap.det_toLin',LinearMap.det_toLin']
  have hT : LinearMap.det T=∏ r, bandPairChartDet q v w r := det_bandPairPivotAction q v w
  rw [hJ,hT,norm_mul] at hNorm
  have hneq : (∏ r, bandPairChartDet q v w r)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ ↦ hx r)
  rw [det_bandPinnedPairChart_fderiv_eq_pivotDerivative q i hx]
  change ‖LinearMap.det P‖=_
  exact (eq_div_iff (norm_ne_zero_iff.mpr hneq)).mpr ((mul_comm _ _).trans hNorm)

theorem abs_det_fderiv_bandPinnedPairChart (q : BandPairPivots G W)
    (i : Site W ℓ) (x : BandPairChartCoordinates q)
    (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    let A := bandPinnedPairMatrix q i x
    let v := pinnedVector i x.1.1
    let w := pinnedVector i x.1.2
    |(fderiv ℝ (bandPinnedPairChart q i) x).det| =
      (‖(pinnedResidualJacobianMatrix A i x.1.1).det‖^2*
        ‖(pinnedResidualJacobianMatrix A i x.1.2).det‖^2)/
        ‖∏ r, bandPairChartDet q v w r‖^2 := by
  intro A v w
  let f := bandPinnedPairChart q i
  let D := fderiv ℂ f x
  have hDiff : HasFDerivAt f D x := (differentiableAt_bandPinnedPairChart q i x hx).hasFDerivAt
  have hReal : fderiv ℝ f x = D.restrictScalars ℝ := (hDiff.restrictScalars ℝ).fderiv
  change |(fderiv ℝ f x).det|=_
  rw [hReal]
  change |LinearMap.det (D.toLinearMap.restrictScalars ℝ)|=_
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  change |Complex.normSq (LinearMap.det D.toLinearMap)|=_
  rw [Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _),
    norm_det_bandPinnedPairChart_fderiv q i x hx,div_pow,mul_pow]

end NHBandPoisson
