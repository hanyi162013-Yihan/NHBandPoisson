module

public import NHBandPoisson.JointAffineJacobianBlocks

/-! The affine right block in the joint chart has the characteristic
polynomial Jacobian of a single pinned eigenpair. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

theorem norm_det_jointAffineRightResidualBlock (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (r : Fin (n+1) → ℂ) (hLast : r (Fin.last n)=1) (hY : Y*ᵥr=0) :
    ‖(jointAffineRightResidualBlock Y r).det‖=‖Y.charpoly.coeff 1‖ := by
  let e : Site 1 (n+1) ≃ Fin (n+1) :=
    Equiv.prodUnique _ _
  let A : BandMatrix 1 (n+1) := Y.submatrix e e
  let v : BandVector 1 (n+1) := r ∘ e
  have hv : v (e.symm (Fin.last n))=1 := by simp [v,hLast]
  have hA : A*ᵥv=0 := by
    change (Y.submatrix e e)*ᵥ(r ∘ e)=0
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (r ∘ e) ∘ e.symm=r := by funext j; simp
    rw [he,hY]
    rfl
  have h := norm_det_updateCol_kernel_eq A (e.symm (Fin.last n)) v (by rw [hv]; exact one_ne_zero) hA
  have hn : -r=(-1:ℂ) • r := by simp
  have hCoeff : A.charpoly=Y.charpoly := by
    simpa only [A,Matrix.reindex_apply,Equiv.symm_symm] using Matrix.charpoly_reindex e.symm Y
  rw [hv,norm_one,one_mul,hCoeff] at h
  unfold jointAffineRightResidualBlock
  rw [hn,Matrix.det_updateCol_smul,norm_mul,norm_neg,norm_one,one_mul]
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.submatrix_updateCol_equiv]
  exact h

theorem norm_det_fderiv_jointSplitEigenpairChart_eq_spectral
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) :
    let Y := jointSplitShiftedMatrix S hS x
    let l := jointChartLine (x.1.1 ∘ Fin.castSucc)
    let r := jointChartLine x.1.2
    let T := jointPathPivotAction l r (jointChartLine_nonzero hx.1) (jointChartLine_nonzero hx.2)
    ‖LinearMap.det (fderiv ℂ (jointSplitEigenpairChart S hS) x).toLinearMap‖=
      ‖Y.charpoly.coeff 1‖*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖/‖LinearMap.det T.toLinearMap‖ := by
  intro Y l r T
  have hr : Y*ᵥr=0 := by
    unfold Y jointSplitShiftedMatrix
    rw [jointSplitChartMatrix_eq]
    exact (jointSupportedEigenpairChart_eigenlines S (p:=(jointSplitChartPack S).symm x) hx).1
  rw [norm_det_fderiv_jointSplitEigenpairChart S hS hx]
  rw [norm_det_jointSplitAffineResidualDerivative]
  exact congrArg (fun c : ℝ ↦ c*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖/‖LinearMap.det T.toLinearMap‖)
    (norm_det_jointAffineRightResidualBlock Y r (Fin.snoc_last _ _) hr)

end NHBandPoisson
