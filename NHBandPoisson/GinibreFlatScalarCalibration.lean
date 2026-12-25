module

public import NHBandPoisson.GinibreFlatCycleJacobiBorder
public import NHBandPoisson.GinibreFrameTangentFourierDeterminant

/-! The flat augmented determinant, the constant Jacobi modes, and the
closing Jacobian combine to the nonconstant tangent determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

private theorem det_ginibreFlatEdgeSchur_eq_prod (l : ℕ) (q : ℝ) :
    (ginibreFlatEdgeSchur (l+1) q).det=
      ∏ j : Fin (l+1), ((ginibreFlatEdgeSchurValue (l+1) q j:ℝ):ℂ) := by
  let u := ginibreUnitaryCycleFourier l
  have h := congrArg Matrix.det (ginibreFlatEdgeSchur_mul_fourier l q)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm u.val.det] at h
  have hu : ‖u.val.det‖=1 := norm_det_complexUnitary_eq_one u
  have hU : u.val.det≠0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  exact mul_right_cancel₀ hU h

private theorem det_ginibreFlatAugmentedSiteEdge_eq_prod (a : ℂ) (ha : ‖a‖^2<1) :
    let r : ℝ := 1-‖a‖^2
    (ginibreFlatAugmentedSiteEdge (l+1) a).det=
      ∏ j : J, ((r*ginibreFlatEdgeSchurValue (l+1) (‖a‖^2) j:ℝ):ℂ) := by
  intro r
  let q := ‖a‖^2
  let Θ := ginibreFlatEdgeTheta (l+1)
  let K := ginibreFlatEdgeKernel (l+1)
  let A := (r:ℂ) • (1:M)
  let B := a • Θ
  let C := (-star a) • Θᴴ
  let iA := (r:ℂ)⁻¹ • (1:M)
  have hr : 0<r := sub_pos.mpr ha
  have hc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hAi : A*iA=1 := by
    simp only [A,iA,Matrix.mul_smul,Matrix.mul_one,smul_smul,inv_mul_cancel₀ hc,mul_inv_cancel₀ hc,one_smul]
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAi
  have hInv : A⁻¹=iA := Matrix.inv_eq_right_inv hAi
  let : Invertible A := ((Matrix.isUnit_iff_isUnit_det _).mpr hA).invertible
  have hAA : a*star a=(q:ℂ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hs : a*((r:ℂ)⁻¹*star a)=((q/r:ℝ):ℂ) := by
    calc
      _ = (a*star a)*(r:ℂ)⁻¹ := by ring
      _ = _ := by rw [hAA]; push_cast; ring
  have hS : K-C*A⁻¹*B=ginibreFlatEdgeSchur (l+1) q := by
    rw [hInv]
    unfold C iA B
    simp only [neg_smul,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_neg,smul_smul,hs,sub_neg_eq_add]
    rfl
  change (Matrix.fromBlocks A B C K).det=_
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,hS,
    det_ginibreFlatEdgeSchur_eq_prod]
  unfold A
  rw [Matrix.det_smul,Matrix.det_one,mul_one]
  simp only [Complex.ofReal_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem ginibreFlatEdgeSchurValue_mul_radial (L j : ℕ) (q : ℝ) (hq : q<1) :
    (1-q)*ginibreFlatEdgeSchurValue L q j=
      (1+(1-2*q)*cycleAveragingFourierValue L j)/3 := by
  unfold ginibreFlatEdgeSchurValue
  field_simp [show 1-q≠0 by linarith]
  ring

set_option maxHeartbeats 3500000 in
theorem ginibreFlatAugmentedSiteEdge_scalar_calibration (a : ℂ) (ha : ‖a‖^2<1) :
    let r : ℝ := 1-‖a‖^2
    ((l+1:ℕ):ℂ)^2*(ginibreFlatAugmentedSiteEdge (l+1) a).det*((3/2:ℂ)*(r:ℂ)⁻¹)=
      (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ) := by
  intro r
  let q := ‖a‖^2
  let m (j : ℕ) := 1+(1-2*q)*cycleAveragingFourierValue (l+1) j
  have hr : 0<r := sub_pos.mpr ha
  have hrc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hD := det_ginibreFlatAugmentedSiteEdge_eq_prod (l:=l) a ha
  change (ginibreFlatAugmentedSiteEdge (l+1) a).det=∏ j : J, ((r*ginibreFlatEdgeSchurValue (l+1) q j:ℝ):ℂ) at hD
  have hValue (j : J) : r*ginibreFlatEdgeSchurValue (l+1) q j=m j/3 :=
    ginibreFlatEdgeSchurValue_mul_radial (l+1) j q ha
  simp only [hValue] at hD
  rw [Fin.prod_univ_succ] at hD
  have h₀ : m 0/3=2*r/3 := by unfold m r q; norm_num [cycleAveragingFourierValue]; ring
  simp only [Fin.val_zero,h₀] at hD
  rw [hD]
  have hProd : (∏ j : Fin l, ((m (j.succ:ℕ)/3:ℝ):ℂ))=
      (∏ j ∈ Finset.range l, (m (j+1):ℂ))/(3:ℂ)^l := by
    change (∏ j : Fin l, ((m ((j:ℕ)+1)/3:ℝ):ℂ))=_
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((m (j+1)/3:ℝ):ℂ))]
    push_cast
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
  rw [hProd]
  have hN : (ginibreTangentFourierDeterminant l q:ℂ)=
      (((l+1:ℕ):ℂ)^2/(3:ℂ)^l)*(∏ j ∈ Finset.range l, (m (j+1):ℂ)) := by
    unfold ginibreTangentFourierDeterminant
    change ((∏ j ∈ Finset.range l, (1-cycleAveragingFourierValue (l+1) (j+1))*m (j+1):ℝ):ℂ)=_
    rw [Finset.prod_mul_distrib,prod_one_sub_cycleAveragingFourierValue]
    push_cast <;> rfl
  change _=(ginibreTangentFourierDeterminant l q:ℂ)
  rw [hN]
  push_cast
  field_simp

set_option maxHeartbeats 2300000 in
theorem ginibreFlatScalarJacobi_calibration (l k : ℕ) (a : ℂ) (ha : ‖a‖^2<1) :
    let d := Fintype.card (Fin k×Fin k)
    let r : ℝ := 1-‖a‖^2
    ((l+1:ℕ):ℂ)^(2*d)*(ginibreRingGaugedAugmentedFlat l k a).det*
      (((3/2:ℂ)*(r:ℂ)⁻¹)^d)=(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^d := by
  intro d r
  rw [← Matrix.det_submatrix_equiv_self (ginibreRingAugmentedTensorEquiv l k)
    (ginibreRingGaugedAugmentedFlat l k a),ginibreRingGaugedAugmentedFlat,
    ginibreRingGaugedAugmented_flat,Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,
    pow_mul,← mul_pow,← mul_pow,ginibreFlatAugmentedSiteEdge_scalar_calibration a ha]

end NHBandPoisson
