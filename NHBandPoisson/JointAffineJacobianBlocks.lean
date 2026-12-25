module

public import NHBandPoisson.JointSplitResidualJacobian
public import NHBandPoisson.OpenRightSpectralColumn

/-! The affine joint residual determinant splits into the right
eigenvalue block and the left principal minor. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

def jointSwapPivotLineMap (n : ℕ) :
    JointPathPivotCoordinates ℂ n →ₗ[ℂ] JointPathPivotCoordinates ℂ n where
  toFun p := (Fin.snoc (α := fun _ ↦ ℂ) p.2 (p.1 (Fin.last n)),p.1 ∘ Fin.castSucc)
  map_add' p q := by
    apply Prod.ext
    · funext j
      refine Fin.lastCases ?_ (fun e ↦ ?_) j <;> simp
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · funext j
      refine Fin.lastCases ?_ (fun e ↦ ?_) j <;> simp
    · rfl

theorem jointSwapPivotLineMap_involutive (n : ℕ) :
    Function.Involutive (jointSwapPivotLineMap n) := by
  intro p
  apply Prod.ext
  · funext j
    refine Fin.lastCases ?_ (fun e ↦ ?_) j <;> simp [jointSwapPivotLineMap]
  · funext j
    simp [jointSwapPivotLineMap]

theorem norm_det_jointSwapPivotLineMap (n : ℕ) :
    ‖LinearMap.det (jointSwapPivotLineMap n)‖=1 := by
  let T := jointSwapPivotLineMap n
  have hT : T.comp T=LinearMap.id := LinearMap.ext (jointSwapPivotLineMap_involutive n)
  have h := congrArg (fun A : JointPathPivotCoordinates ℂ n →ₗ[ℂ] JointPathPivotCoordinates ℂ n ↦
    ‖LinearMap.det A‖) hT
  rw [LinearMap.det_comp,LinearMap.det_id,norm_mul,norm_one] at h
  have he : (‖LinearMap.det T‖-1)*(‖LinearMap.det T‖+1)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

noncomputable def jointAffineRightResidualBlock (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (r : Fin (n+1) → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Y.updateCol (Fin.last n) (-r)

theorem jointAffineRightResidualBlock_mulVec (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (r d : Fin (n+1) → ℂ) :
    jointAffineRightResidualBlock Y r *ᵥ d=
      Y*ᵥjointZeroExtend n (d ∘ Fin.castSucc)-d (Fin.last n) • r := by
  funext j
  simp only [jointAffineRightResidualBlock,Matrix.mulVec,dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have hneq (e : Fin n) : e.castSucc≠Fin.last n := by
    intro h
    have hi := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_last] at hi
    exact e.isLt.ne hi
  have hC (e : Fin n) : Y.updateCol (Fin.last n) (-r) j e.castSucc=Y j e.castSucc :=
    Matrix.updateCol_ne (hneq e)
  simp only [hC,Matrix.updateCol_self,jointZeroExtend,
    LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,mul_zero,add_zero,
    Pi.neg_apply]
  ring

theorem jointRestrictCastSucc_vecMul_zeroExtend (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l : Fin n → ℂ) :
    jointRestrictCastSucc n (jointZeroExtend n l ᵥ*Y)=
      (Y.submatrix Fin.castSucc Fin.castSucc).vecMulLinear l := by
  funext j
  change (∑ i, jointZeroExtend n l i * Y i j.castSucc)=_
  rw [Fin.sum_univ_castSucc]
  simp [jointZeroExtend,Matrix.vecMul,dotProduct]

noncomputable def blockLowerLinearMap {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] F) (D : F →ₗ[ℂ] F) :
    E × F →ₗ[ℂ] E × F :=
  let s := LinearEquiv.prodComm ℂ E F
  s.symm.toLinearMap.comp ((blockUpperLinearMap D B A).comp s.toLinearMap)

theorem det_blockLowerLinearMap {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F]
    (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] F) (D : F →ₗ[ℂ] F) :
    LinearMap.det (blockLowerLinearMap A B D)=LinearMap.det A*LinearMap.det D := by
  calc
    _ = LinearMap.det (blockUpperLinearMap D B A) :=
      LinearMap.det_conj _ (LinearEquiv.prodComm ℂ E F).symm
    _ = _ := by rw [det_blockUpperLinearMap,mul_comm]

set_option maxHeartbeats 1600000 in
theorem norm_det_jointSplitAffineResidualDerivative
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    let Y := jointSplitShiftedMatrix S hS x
    let r := jointChartLine x.1.2
    ‖LinearMap.det (jointSplitAffineResidualDerivative S hS x)‖=
      ‖(jointAffineRightResidualBlock Y r).det‖*
        ‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖ := by
  intro Y r
  let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
  let J := jointSplitAffineResidualDerivative S hS x
  let T := jointSwapPivotLineMap n
  let A := (jointAffineRightResidualBlock Y r).mulVecLin
  let B : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    -((LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) ↦ ℂ) (Fin.last n)).smulRight
      (jointRestrictCastSucc n l))
  let D := (Y.submatrix Fin.castSucc Fin.castSucc).vecMulLinear
  have he : J.comp T=blockLowerLinearMap A B D := by
    apply LinearMap.ext
    intro p
    have hZ : (T p).1 (Fin.last n)=p.1 (Fin.last n) := by simp [T,jointSwapPivotLineMap]
    have hL : (T p).1 ∘ Fin.castSucc=p.2 := by funext e; simp [T,jointSwapPivotLineMap]
    apply Prod.ext
    · change Y*ᵥ jointZeroExtend n (p.1 ∘ Fin.castSucc)-(T p).1 (Fin.last n) • r=A p.1
      rw [hZ]
      exact (jointAffineRightResidualBlock_mulVec Y r p.1).symm
    · change jointRestrictCastSucc n
        (jointZeroExtend n ((T p).1 ∘ Fin.castSucc) ᵥ*Y-(T p).1 (Fin.last n) • l)=D p.2+B p.1
      rw [hL,hZ,map_sub,map_smul,jointRestrictCastSucc_vecMul_zeroExtend]
      rfl
  have h := congrArg (fun A : JointPathPivotCoordinates ℂ n →ₗ[ℂ] JointPathPivotCoordinates ℂ n ↦
    ‖LinearMap.det A‖) he
  rw [LinearMap.det_comp,det_blockLowerLinearMap,norm_mul,norm_mul,norm_det_jointSwapPivotLineMap,mul_one] at h
  have hA : LinearMap.det A=(jointAffineRightResidualBlock Y r).det := LinearMap.det_toLin' _
  have hD : LinearMap.det D=(Y.submatrix Fin.castSucc Fin.castSucc).det := by
    dsimp only [D]
    rw [← Matrix.mulVecLin_transpose]
    exact (LinearMap.det_toLin' _).trans (Matrix.det_transpose _)
  simpa only [J,hA,hD] using h

end NHBandPoisson
