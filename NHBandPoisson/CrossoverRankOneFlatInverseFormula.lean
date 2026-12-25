module

public import NHBandPoisson.CrossoverRankOneFlatSchurCovariance
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay

/-! The four blocks of the flat augmented inverse are finite differences
of the scalar flat edge Green function. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

theorem crossoverRankOneFlatAugmentedInverse_eq (a : ℂ) (ha : ‖a‖^2<1) :
    let q := ‖a‖^2
    let r : ℂ := ((1-q:ℝ):ℂ)
    let Θ := ginibreFlatEdgeTheta (l+1)
    let P := (ginibreFlatEdgeSchur (l+1) q)⁻¹
    (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ =
      Matrix.fromBlocks (r⁻¹ • (1:M)-((q:ℂ)/r^2) • (Θ*P*Θᴴ))
        (-(a/r) • (Θ*P)) ((star a/r) • (P*Θᴴ)) P := by
  intro q r Θ P
  let A := r • (1:M)
  let B := a • Θ
  let C := (-star a) • Θᴴ
  let D := ginibreFlatEdgeKernel (l+1)
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let A' := r⁻¹ • (1:M)
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'
  have hAA : A*A'=1 := by
    simp only [A,A',Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hr,one_smul]
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAA
  have hInv : A⁻¹=A' := Matrix.inv_eq_right_inv hAA
  have hNorm : a*star a=(q:ℂ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hSchur : D-C*A⁻¹*B=ginibreFlatEdgeSchur (l+1) q := by
    rw [hInv]
    simp only [A',B,C,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul]
    have hScale : a*(r⁻¹*(-star a))= -((q/(1-q):ℝ):ℂ) := by
      rw [Complex.ofReal_div,← hNorm,div_eq_mul_inv]
      change _=-(a*star a*r⁻¹)
      ring
    rw [hScale,neg_smul,sub_neg_eq_add]
    simp only [ginibreFlatEdgeSchur,Complex.coe_smul,D,Θ]
  have hS : IsUnit (D-C*A⁻¹*B).det := by
    rw [hSchur]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_ginibreFlatEdgeSchur (l+1) (sq_nonneg ‖a‖) ha).isUnit
  let := Matrix.invertibleOfIsUnitDet A hA
  have hS' : IsUnit (D-C*⅟A*B).det := by simpa only [Matrix.invOf_eq_nonsing_inv] using hS
  let := Matrix.invertibleOfIsUnitDet (D-C*⅟A*B) hS'
  let := Matrix.fromBlocks₁₁Invertible A B C D
  have h := Matrix.invOf_fromBlocks₁₁_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv,hSchur] at h
  simp only [hInv] at h
  change (Matrix.fromBlocks A B C D)⁻¹=_
  rw [h]
  congr 1
  · simp only [A',B,C,P,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul]
    rw [sub_eq_add_neg,← neg_smul]
    congr 2
    rw [← hNorm,div_eq_mul_inv,← inv_pow]
    ring
  · simp only [A',B,P,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,neg_smul,div_eq_mul_inv]
  · simp only [A',C,P,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,neg_smul,div_eq_mul_inv,
      mul_neg,neg_neg]
    simp only [smul_neg,neg_neg,smul_smul,mul_comm r⁻¹ (star a)]

private theorem crossoverRankOneFlatTheta_apply (i j : J) :
    ginibreFlatEdgeTheta (l+1) i j=
      (1/3:ℂ)*((if j=i-1 then 1 else 0)-(if j=i then 1 else 0)) := by
  have he : i=j+1 ↔ j=i-1 := ⟨fun h ↦ by rw [h]; abel,fun h ↦ by rw [h]; abel⟩
  simp [ginibreFlatEdgeTheta,ginibreForwardShiftComplex,Equiv.Perm.permMatrix,finRotate_apply,he,
    Matrix.one_apply,eq_comm (a:=i) (b:=j),Complex.real_smul,eq_comm (a:=i-1) (b:=j)]

theorem crossoverRankOneFlatTheta_mul_apply (P : M) (i j : J) :
    (ginibreFlatEdgeTheta (l+1)*P) i j=(P (i-1) j-P i j)/3 := by
  simp only [Matrix.mul_apply,crossoverRankOneFlatTheta_apply,mul_assoc,← Finset.mul_sum,sub_mul,
    Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem crossoverRankOneFlatMul_thetaAdjoint_apply (P : M) (i j : J) :
    (P*(ginibreFlatEdgeTheta (l+1))ᴴ) i j=(P i (j-1)-P i j)/3 := by
  have h (k : J) : star (ginibreFlatEdgeTheta (l+1) j k)=ginibreFlatEdgeTheta (l+1) j k := by
    rw [crossoverRankOneFlatTheta_apply]
    split_ifs <;> simp
  simp_rw [Matrix.mul_apply,Matrix.conjTranspose_apply,h]
  simp only [crossoverRankOneFlatTheta_apply,← mul_assoc,
    mul_comm (P i _) ((1/3:ℂ)),mul_assoc,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end NHBandPoisson
