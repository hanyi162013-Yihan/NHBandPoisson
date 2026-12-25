module

public import NHBandPoisson.JointProjectiveMark
public import NHBandPoisson.OpenJointBranchArea
public import NHBandPoisson.OpenKernelRowMoments

/-! The ordinary open spectral mark in the square joint chart. -/

@[expose] public section

open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem gammaAdjugateNumerator_openJointScalar (hW : 0<W) (hℓ : 0<ℓ) (Y : BandMatrix W ℓ) :
    let S := openJointScalarSupport hW hℓ
    let e := openJointScalarSiteEquiv W ℓ hW hℓ
    gammaAdjugateNumerator OpenAdjacent Y=
      jointSupportedAdjugateMass S (Y.submatrix e e)/(3*(W:ℝ)) := by
  intro S e
  unfold gammaAdjugateNumerator jointSupportedAdjugateMass
  rw [Matrix.adjugate_submatrix_equiv_self]
  congr 1
  let J := OpenDirectedEntry W ℓ
  let q := openJointScalarEntryEquiv hW hℓ
  let d := openKernelAllRowIndexEquiv W ℓ
  let f (p : J) := ‖Y.adjugate p.val.2 p.val.1‖^2
  calc
    _ = ∑ p : (Σ r : Site W ℓ, OpenKernelActive r), f (d p) := (Fintype.sum_sigma' _).symm
    _ = ∑ p : J, f p := d.sum_comp f
    _ = _ := (q.sum_comp f).symm

theorem jointLabeledEigenvalue_openJointScalar (hW : 0<W) (hℓ : 0<ℓ)
    (x : OpenDirectedEntry W ℓ → ℂ) (j : JointSpectralLabel (OpenJointScalarCount W ℓ)) :
    let A := assembleOpen x
    let e := openJointScalarSiteEquiv W ℓ hW hℓ
    jointLabeledEigenvalue (openJointScalarSupport hW hℓ) j (openJointScalarEntries hW hℓ x)=
      orderedEigenvalues A (Fin.cast (Fintype.card_congr e) j) := by
  intro A e
  unfold jointLabeledEigenvalue
  rw [jointMatrixOfEntries_openJointScalarEntries]
  have hC : (A.submatrix e e).charpoly=A.charpoly := Matrix.charpoly_reindex e.symm A
  have hR : rootList (A.submatrix e e)=rootList A := by
    unfold rootList
    rw [hC]
  change orderedEigenvalues (A.submatrix e e) j=orderedEigenvalues A (Fin.cast (Fintype.card_congr e) j)
  simp only [orderedEigenvalues,List.get_eq_getElem,Fin.val_cast,hR]

theorem jointLabeledShift_openJointScalar (hW : 0<W) (hℓ : 0<ℓ)
    (x : OpenDirectedEntry W ℓ → ℂ) (j : JointSpectralLabel (OpenJointScalarCount W ℓ)) :
    let S := openJointScalarSupport hW hℓ
    let A := assembleOpen x
    let e := openJointScalarSiteEquiv W ℓ hW hℓ
    let z := jointLabeledEigenvalue S j (openJointScalarEntries hW hℓ x)
    jointLabeledShift S j (openJointScalarEntries hW hℓ x)=(A-z • 1).submatrix e e := by
  intro S A e z
  unfold jointLabeledShift
  rw [jointMatrixOfEntries_openJointScalarEntries]
  change A.submatrix e e-z • 1=(A-z • 1).submatrix e e
  have h : (A-z • (1:BandMatrix W ℓ)).submatrix e e=A.submatrix e e-z • (1:Matrix _ _ ℂ).submatrix e e := rfl
  rw [h,Matrix.submatrix_one_equiv]

theorem boxTotalSpectralMark_eq_openJointProjectiveLineMark (hW : 0<W) (hℓ : 0<ℓ)
    (x : OpenDirectedEntry W ℓ → ℂ) (j : JointSpectralLabel (OpenJointScalarCount W ℓ))
    (hReg : JointLabeledCofactorsNonzero (openJointScalarSupport hW hℓ) j (openJointScalarEntries hW hℓ x)) :
    let S := openJointScalarSupport hW hℓ
    let A := assembleOpen x
    let z := jointLabeledEigenvalue S j (openJointScalarEntries hW hℓ x)
    let Y := jointLabeledShift S j (openJointScalarEntries hW hℓ x)
    let i := Fin.last (OpenJointScalarCount W ℓ)
    let L := normalizedGaussianDirection (jointPinnedAdjugateLine Yᵀ i)
    let R := normalizedGaussianDirection (jointPinnedAdjugateLine Y i)
    boxTotalSpectralMark OpenAdjacent A z=jointProjectiveLineMark W S L R := by
  intro S A z Y i L R
  let e := openJointScalarSiteEquiv W ℓ hW hℓ
  let l := jointPinnedAdjugateLine Yᵀ i
  let r := jointPinnedAdjugateLine Y i
  have hY : Y=(A-z • 1).submatrix e e := jointLabeledShift_openJointScalar hW hℓ x j
  have hZ : A.charpoly.IsRoot z := by
    rw [show z=orderedEigenvalues A (Fin.cast (Fintype.card_congr e) j) from
      jointLabeledEigenvalue_openJointScalar hW hℓ x j]
    exact orderedEigenvalues_isRoot _ _
  have hC (p : Site W ℓ) : (principalMinor (shiftedBandMatrix A z) p).det≠0 := by
    have h := hReg (e.symm p)
    change Y.adjugate (e.symm p) (e.symm p)≠0 at h
    rwa [hY,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,
      Equiv.apply_symm_apply,adjugate_diag_eq_principalMinor_det] at h
  have hChar : Y.charpoly=(A-z • 1).charpoly := by
    rw [hY]
    exact Matrix.charpoly_reindex e.symm (A-z • 1)
  have hDet : Y.det=0 := det_jointLabeledShift S j (openJointScalarEntries hW hℓ x)
  have hPinR : r i=1 := jointPinnedAdjugateLine_at_pin Y i (hReg i)
  have hPinL : l i=1 := by
    apply jointPinnedAdjugateLine_at_pin
    simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hReg i
  have hMinor : (Y.submatrix Fin.castSucc Fin.castSucc).det≠0 := by
    rw [← adjugate_diag_last_eq_castSuccMinor]
    exact hReg i
  rw [boxTotalSpectralMark_eq_gammaAdjugateMark _ hW A z hZ hC,gammaAdjugateMark,
    gammaAdjugateNumerator_openJointScalar hW hℓ,← hY,← hChar]
  exact jointProjectiveLineMark_eq_adjugateMass W S Y l r hPinL hPinR
    (jointPinnedAdjugateLine_transpose_vecMul Y i hDet) (mulVec_jointPinnedAdjugateLine Y i hDet) hMinor

end NHBandPoisson
