module

public import NHBandPoisson.JointSplitMatrixDerivative

/-! The pivot derivative is the negative affine line-and-spectral
derivative followed by the inverse matrix constraint map. -/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointSplitShiftedMatrix (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  jointSplitChartMatrix S hS x-(jointSplitSpectral S x) • 1

def jointRestrictCastSucc (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun u := u ∘ Fin.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def jointSplitAffineResidualDerivative (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    JointPathPivotCoordinates ℂ n →ₗ[ℂ] JointPathPivotCoordinates ℂ n :=
  let Y := jointSplitShiftedMatrix S hS x
  let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
  let r := jointChartLine x.1.2
  let inl := LinearMap.inl ℂ (JointPathPivotCoordinates ℂ n) (JointOffPivotEntry S → ℂ)
  let Z := (jointSplitSpectral S).comp inl
  let L := (jointSplitLeftLineLinear S).comp inl
  let R := (jointSplitRightLineLinear S).comp inl
  (Y.mulVecLin.comp R-Z.smulRight r).prod
    ((jointRestrictCastSucc n).comp (Y.vecMulLinear.comp L-Z.smulRight l))

set_option maxHeartbeats 1600000 in
theorem jointPathPivotAction_comp_splitPivotDerivative
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) :
    let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
    let r := jointChartLine x.1.2
    ((jointPathPivotAction l r (jointChartLine_nonzero hx.1) (jointChartLine_nonzero hx.2)).toLinearMap).comp
      (jointSplitPivotDerivative S hS x)=-jointSplitAffineResidualDerivative S hS x := by
  let X := JointSplitChartCoordinates S
  let M := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
  let C := jointSplitEigenpairChart S hS
  let Y := jointSplitShiftedMatrix S hS
  let l (y : X) := jointChartLine (y.1.1 ∘ Fin.castSucc)
  let r (y : X) := jointChartLine y.1.2
  let L := (jointSplitLeftLineLinear S).toContinuousLinearMap
  let R := (jointSplitRightLineLinear S).toContinuousLinearMap
  let Z := (jointSplitSpectral S).toContinuousLinearMap
  let A' := (jointSplitMatrixAssembly S hS).comp (fderiv ℂ C x)
  let Y' := A'-Z.smulRight (1:M)
  have hA := (jointSplitMatrixAssembly S hS).hasFDerivAt.comp x
    (differentiableAt_jointSplitEigenpairChart S hS hx).hasFDerivAt
  have hY : HasFDerivAt Y Y' x := hA.sub (Z.smulRight (1:M)).hasFDerivAt
  have hL : HasFDerivAt l L x := hasFDerivAt_jointSplitLeftLine S x
  have hR : HasFDerivAt r R x := hasFDerivAt_jointSplitRightLine S x
  have hNear := (isOpen_jointSplitChartNonzeroDomain S).mem_nhds hx
  have hC : ∀ᶠ y in 𝓝 x, Y y *ᵥ r y=0 ∧ l y ᵥ* Y y=0 := by
    filter_upwards [hNear] with y hy
    have he := jointSupportedEigenpairChart_eigenlines S
      (p:=(jointSplitChartPack S).symm y) hy
    have hY₁ : Y y=jointSupportedEigenpairChart S ((jointSplitChartPack S).symm y)-(jointSplitSpectral S y) • 1 := by
      unfold Y jointSplitShiftedMatrix
      rw [jointSplitChartMatrix_eq]
    rw [hY₁]
    exact he
  apply LinearMap.ext
  intro p
  let b := jointSplitPivotDerivative S hS x p
  have hFree : fderiv ℂ C x (p,0)=(b,0) :=
    Prod.ext rfl (fderiv_jointSplitEigenpairChart_free S hS hx (p,0))
  have hDer : Y' (p,0)=jointPathPivotMatrix b-Z (p,0) • 1 := by
    have hA₁ : A' (p,0)=jointPathPivotMatrix b := by
      change jointSplitMatrixAssembly S hS (fderiv ℂ C x (p,0))=_
      rw [hFree,jointSplitMatrixAssembly_pivot]
    exact congrArg (fun B : M ↦ B-Z (p,0) • 1) hA₁
  have hr := mulVec_constraint_firstOrder hY hR (hC.mono fun _ hy ↦ hy.1) (p,0)
  have hl := vecMul_constraint_firstOrder hY hL (hC.mono fun _ hy ↦ hy.2) (p,0)
  rw [hDer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hr
  rw [hDer,Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_one] at hl
  have hr' : jointPathPivotMatrix b *ᵥ r x=
      -(Y x*ᵥ R (p,0)-Z (p,0) • r x) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _=(jointPathPivotMatrix b*ᵥr x-Z (p,0) • r x)+Y x*ᵥ R (p,0) := by abel
      _=_ := hr
  have hl' : l x ᵥ* jointPathPivotMatrix b=
      -(L (p,0) ᵥ* Y x-Z (p,0) • l x) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _=(l x ᵥ*jointPathPivotMatrix b-Z (p,0) • l x)+L (p,0) ᵥ*Y x := by abel
      _=_ := hl
  change jointPathPivotAction (l x) (r x) _ _ b=
    -((Y x*ᵥ R (p,0)-Z (p,0) • r x),(L (p,0) ᵥ* Y x-Z (p,0) • l x) ∘ Fin.castSucc)
  rw [← jointPathReducedAction_pivotMatrix]
  apply Prod.ext
  · exact hr'
  · funext j
    exact congrFun hl' j.castSucc


theorem norm_det_fderiv_jointSplitEigenpairChart
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) :
    let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
    let r := jointChartLine x.1.2
    let T := jointPathPivotAction l r (jointChartLine_nonzero hx.1) (jointChartLine_nonzero hx.2)
    ‖LinearMap.det (fderiv ℂ (jointSplitEigenpairChart S hS) x).toLinearMap‖=
      ‖LinearMap.det (jointSplitAffineResidualDerivative S hS x)‖ / ‖LinearMap.det T.toLinearMap‖ := by
  intro l r T
  let P := jointSplitPivotDerivative S hS x
  let J := jointSplitAffineResidualDerivative S hS x
  have hDet := congrArg LinearMap.det (jointPathPivotAction_comp_splitPivotDerivative S hS hx)
  change LinearMap.det (T.toLinearMap.comp P)=LinearMap.det (-J) at hDet
  rw [LinearMap.det_comp] at hDet
  have hNeg : ‖LinearMap.det (-J)‖=‖LinearMap.det J‖ := by
    rw [← neg_one_smul ℂ J,LinearMap.det_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hNorm := congrArg (fun z : ℂ ↦ ‖z‖) hDet
  rw [hNeg,norm_mul] at hNorm
  have hNonzero : LinearMap.det T.toLinearMap≠0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  rw [det_fderiv_jointSplitEigenpairChart S hS hx]
  exact (eq_div_iff (norm_ne_zero_iff.mpr hNonzero)).mpr ((mul_comm _ _).trans hNorm)

end NHBandPoisson
