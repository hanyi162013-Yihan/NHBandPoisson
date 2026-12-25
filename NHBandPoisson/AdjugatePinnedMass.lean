module

public import NHBandPoisson.InverseOverlapCofactorIdentity
import Mathlib.Tactic.Ring

/-! An expression in the diagonal blocks of the adjugate gives the
cofactor-weighted inverse overlap without choosing a left eigenvector. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem adjugate_apply_eq_pinned_outer {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℂ) (v : I → ℂ) (i : I) (hSv : S *ᵥ v=0) (hi : v i=1) (r c : I) :
    S.adjugate r c=v r*S.adjugate i c := by
  let T := S.updateRow c (Pi.single r 1)
  have hTv : T *ᵥ v=Pi.single c (v r) := by
    funext j
    by_cases hj : j=c
    · subst j
      simp [T,Matrix.mulVec,dotProduct,Matrix.updateRow_apply,Pi.single_apply,ite_mul]
    · have hz : (S *ᵥ v) j=0 := by rw [hSv]; rfl
      simpa [T,Matrix.mulVec,dotProduct,Matrix.updateRow_apply,hj,Pi.single_apply] using hz
  have hTA : T.adjugate i c=S.adjugate i c := by
    rw [Matrix.adjugate_apply,Matrix.adjugate_apply]
    have hU : T.updateRow c (Pi.single i 1)=S.updateRow c (Pi.single i 1) := by
      apply Matrix.ext
      intro j k
      by_cases hj : j=c <;> simp [T,Matrix.updateRow_apply,hj]
    rw [hU]
  have hTD : T.det=S.adjugate r c := by rw [Matrix.adjugate_apply]
  have h := Matrix.adjugate_mul T
  have hVec : T.adjugate *ᵥ Pi.single c (v r)=T.det • v := by
    rw [← hTv,Matrix.mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hAt := congrFun hVec i
  change (∑ j, T.adjugate i j*(Pi.single c (v r) : I → ℂ) j)=T.det*v i at hAt
  simp only [Pi.single_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hi,mul_one,hTA,hTD] at hAt
  simpa only [mul_comm] using hAt.symm

theorem norm_adjugate_shift_eq_norm_pinnedJacobian_cofactor (A : BandMatrix W ℓ)
    (i j : Site W ℓ) (x : BandVector W ℓ) :
    ‖(A-x i • 1).adjugate i j‖=‖(pinnedResidualJacobianMatrix A i x).adjugate i j‖ := by
  let S : BandMatrix W ℓ := A-x i • 1
  let J := pinnedResidualJacobianMatrix A i x
  let I := {k : Site W ℓ // k≠j}
  let e : I → Site W ℓ := Subtype.val
  let f (k : I) := Equiv.swap j i k.val
  have hEq : S.submatrix e f=J.submatrix e f := by
    apply Matrix.ext
    intro r c
    have hci : f c≠i := by
      intro h
      apply c.property
      exact (Equiv.swap j i).injective (h.trans (Equiv.swap_apply_left j i).symm)
    change S r.val (f c)=J r.val (f c)
    simp only [S,J,pinnedResidualJacobianMatrix_apply,ite_eq_right hci,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  change ‖S.adjugate i j‖=‖J.adjugate i j‖
  rw [norm_adjugate_eq_norm_det_delete S j i,norm_adjugate_eq_norm_det_delete J j i]
  exact congrArg (fun B : Matrix I I ℂ ↦ ‖B.det‖) hEq

noncomputable def inverseOverlapAdjugateNumerator (S : BandMatrix W ℓ) : ℝ :=
  (∑ b : Fin ℓ, ∑ r : Fin W, ∑ c : Fin W, ‖S.adjugate (b,r) (b,c)‖^2)/(W:ℝ)

theorem inverseOverlapAdjugateNumerator_nonneg (S : BandMatrix W ℓ) :
    0 ≤ inverseOverlapAdjugateNumerator S := by unfold inverseOverlapAdjugateNumerator; positivity

theorem inverseOverlapAdjugateNumerator_eq_cofactorSum (A : BandMatrix W ℓ)
    (i : Site W ℓ) (x : BandVector W ℓ) (hEigen : A *ᵥ pinnedVector i x=x i • pinnedVector i x) :
    inverseOverlapAdjugateNumerator (A-x i • 1)=
      ∑ r, (blockMass (pinnedVector i x) r.1/(W:ℝ))*‖(pinnedResidualJacobianMatrix A i x).adjugate i r‖^2 := by
  let S : BandMatrix W ℓ := A-x i • 1
  let J := pinnedResidualJacobianMatrix A i x
  let v := pinnedVector i x
  have hS : S *ᵥ v=0 := by
    unfold S
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hEigen,sub_self]
  have hTerm (b : Fin ℓ) (r c : Fin W) :
      ‖S.adjugate (b,r) (b,c)‖^2=‖v (b,r)‖^2*‖J.adjugate i (b,c)‖^2 := by
    rw [adjugate_apply_eq_pinned_outer S v i hS (pinnedVector_at_pin i x),norm_mul,mul_pow]
    rw [norm_adjugate_shift_eq_norm_pinnedJacobian_cofactor]
  change inverseOverlapAdjugateNumerator S=∑ r, (blockMass v r.1/(W:ℝ))*‖J.adjugate i r‖^2
  unfold inverseOverlapAdjugateNumerator
  simp_rw [hTerm]
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,Finset.sum_div]
  unfold blockMass
  apply Finset.sum_congr rfl
  intro c _
  ring

end NHBandPoisson
