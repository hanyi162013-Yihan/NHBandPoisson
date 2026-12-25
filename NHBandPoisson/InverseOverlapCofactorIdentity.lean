module

public import NHBandPoisson.CofactorDeletion
public import NHBandPoisson.DeletedJacobianMoments
public import NHBandPoisson.ConstraintDensity
import Mathlib.Tactic.Ring

/-! The row of spectral cofactors is a left eigenrow. Its pairing with
the right vector is the pinned Jacobian determinant up to sign. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def inverseOverlapFromLeftRow (v L : BandVector W ℓ) : ℝ :=
  (∑ r, blockMass v r.1*‖L r‖^2)/((W:ℝ)*‖L ⬝ᵥ v‖^2)

theorem pinnedResidualJacobian_adjugate_row_dot (A : BandMatrix W ℓ)
    (i : Site W ℓ) (x : BandVector W ℓ) :
    (pinnedResidualJacobianMatrix A i x).adjugate i ⬝ᵥ pinnedVector i x=
      -(pinnedResidualJacobianMatrix A i x).det := by
  let J := pinnedResidualJacobianMatrix A i x
  let v := pinnedVector i x
  have hCol (r : Site W ℓ) : J r i= -v r := by
    simp [J,v,pinnedResidualJacobianMatrix_apply]
  change (∑ r, J.adjugate i r*v r)= -J.det
  rw [Matrix.det_eq_sum_mul_adjugate_col J i,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun r _ ↦ by rw [hCol]; ring)

theorem pinnedResidualJacobian_adjugate_row_left (A : BandMatrix W ℓ)
    (i : Site W ℓ) (x : BandVector W ℓ) (hEigen : A *ᵥ pinnedVector i x=x i • pinnedVector i x) :
    (pinnedResidualJacobianMatrix A i x).adjugate i ᵥ* (A-x i • 1)=0 := by
  let J := pinnedResidualJacobianMatrix A i x
  let L := J.adjugate i
  let S : BandMatrix W ℓ := A-x i • 1
  let v := pinnedVector i x
  let u := L ᵥ* S
  have hS : S *ᵥ v=0 := by
    unfold S
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hEigen,sub_self]
  have hCol (j : Site W ℓ) (hj : j≠i) : u j=0 := by
    have hJ (r : Site W ℓ) : S r j=J r j := by
      simp only [S,J,pinnedResidualJacobianMatrix_apply,ite_eq_right hj,Matrix.sub_apply,
        Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    change (∑ r, J.adjugate i r*S r j)=0
    simp_rw [hJ]
    change (J.adjugate*J) i j=0
    rw [Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hj.symm,smul_zero]
  have hPair : u ⬝ᵥ v=0 := by
    unfold u
    rw [← Matrix.dotProduct_mulVec,hS,dotProduct_zero]
  change u=0
  funext j
  by_cases hj : j=i
  · subst j
    change (∑ r, u r*v r)=0 at hPair
    rw [Fintype.sum_eq_single i (fun r hr ↦ by rw [hCol r hr,zero_mul]),show v i=1 from pinnedVector_at_pin i x,mul_one] at hPair
    exact hPair
  · exact hCol j hj

theorem pinnedResidualJacobian_sq_mul_inverseOverlap_le (hW : 0<W)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (x : BandVector W ℓ) :
    let J := pinnedResidualJacobianMatrix A i x
    let L := J.adjugate i
    let v := pinnedVector i x
    ‖J.det‖^2*inverseOverlapFromLeftRow v L≤
      ∑ r, (blockMass v r.1/(W:ℝ))*‖L r‖^2 := by
  let J := pinnedResidualJacobianMatrix A i x
  let L := J.adjugate i
  let v := pinnedVector i x
  change ‖J.det‖^2*inverseOverlapFromLeftRow v L≤∑ r, (blockMass v r.1/(W:ℝ))*‖L r‖^2
  have hDot : L ⬝ᵥ v=-J.det := pinnedResidualJacobian_adjugate_row_dot A i x
  have hW' : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
  by_cases hJ : J.det=0
  · rw [hJ,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
    apply Finset.sum_nonneg
    intro r _
    unfold blockMass
    positivity
  · unfold inverseOverlapFromLeftRow
    rw [hDot,norm_neg]
    have hD : ‖J.det‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hJ)
    have hEq : (∑ r, (blockMass v r.1/(W:ℝ))*‖L r‖^2)=
        (∑ r, blockMass v r.1*‖L r‖^2)/(W:ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun r _ ↦ by ring)
    rw [hEq]
    apply le_of_eq
    field_simp

theorem norm_deletedPinnedResidualJacobian_eq_cofactor
    (i r : Site W ℓ) (x : BandVector W ℓ) (y : BandRows W ℓ) :
    ‖(deletedPinnedResidualJacobian i r x y).det‖=
      ‖(pinnedResidualJacobianMatrix
        (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y) i x).adjugate i r‖ :=
  (norm_adjugate_eq_norm_det_delete _ r i).symm

end NHBandPoisson
