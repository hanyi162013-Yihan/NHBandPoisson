module

public import NHBandPoisson.JointFullConstraintGram

/-! The spectral factors in the affine Jacobian separate into
an adjugate norm, the left-right overlap, and the pin masses. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

theorem jointAdjugate_apply_eq_pinned_lines {I : Type*} [Fintype I] [DecidableEq I]
    (Y : Matrix I I ℂ) (l r : I → ℂ) (i : I) (hl : l i=1) (hr : r i=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) (a b : I) :
    Y.adjugate a b=r a*l b*Y.adjugate i i := by
  rw [adjugate_apply_eq_pinned_outer Y r i hR hr a b]
  have hLT : Yᵀ*ᵥl=0 := by rw [Matrix.mulVec_transpose,hL]
  have h := adjugate_apply_eq_pinned_outer Yᵀ l i hLT hl b i
  rw [← Matrix.adjugate_transpose,Matrix.transpose_apply,Matrix.transpose_apply] at h
  rw [h,mul_assoc]

theorem adjugate_diag_last_eq_castSuccMinor (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Y.adjugate (Fin.last n) (Fin.last n)=(Y.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,Fin.val_last,← two_mul,
    pow_mul,neg_one_sq,one_pow,one_mul]

theorem norm_charpoly_coeff_one_eq_pinnedOverlap_mul_minor (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    ‖Y.charpoly.coeff 1‖=‖∑ j,l j*r j‖*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖ := by
  rw [← norm_det_jointAffineRightResidualBlock Y r hr hR]
  let i := Fin.last n
  have h (j : Fin (n+1)) : Y.adjugate i j=l j*Y.adjugate i i := by
    have hri : r i=1 := hr
    simpa only [hri,one_mul] using jointAdjugate_apply_eq_pinned_lines Y l r i hl hr hL hR i j
  unfold jointAffineRightResidualBlock
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_apply,dotProduct]
  change ‖∑ j,Y.adjugate i j*(-r j)‖=_
  have hSum : (∑ j,Y.adjugate i j*(-r j))=-(∑ j,l j*r j)*Y.adjugate i i := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [h j]
    ring
  rw [hSum,norm_mul,norm_neg,adjugate_diag_last_eq_castSuccMinor]

noncomputable def jointAdjugateFrobeniusSq (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖Y.adjugate i j‖^2

theorem jointAdjugateFrobeniusSq_eq_pinnedMinor (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    jointAdjugateFrobeniusSq Y=
      directionLengthSq l*directionLengthSq r*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2 := by
  let m := ‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2
  unfold jointAdjugateFrobeniusSq directionLengthSq
  calc
    _=(∑ i,∑ j,‖r i‖^2*‖l j‖^2*m) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [jointAdjugate_apply_eq_pinned_lines Y l r (Fin.last n) hl hr hL hR i j,
        norm_mul,norm_mul,mul_pow,mul_pow,adjugate_diag_last_eq_castSuccMinor]
    _=_ := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum]
      rw [← Finset.sum_mul,mul_comm (∑ i, ‖r i‖^2)]

end NHBandPoisson
