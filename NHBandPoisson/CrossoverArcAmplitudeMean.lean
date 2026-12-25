module

public import NHBandPoisson.CrossoverArcAmplitudeMeanNorm
public import NHBandPoisson.CrossoverArcSpatialRingFactorization

/-! The Schur-regressed amplitude mean is the row-normalized local rank-one
kernel, with a diagonal spectral shift. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Fin 1
local notation "I" => J × K
local notation "P" => Fin l

private theorem ringAmplitudeConstraintCovariance_apply
    (Q : Matrix I K ℂ) (i : J) :
    flagConstraintCovariance (ginibreRingAmplitudeActive i) Q 0 0=
      (crossoverArcAmplitudeNeighborMass (fun j ↦ Q (j,0) 0) i:ℂ)/3 := by
  unfold flagConstraintCovariance
  rw [Matrix.mul_apply]
  simp only [ginibreRingAmplitudeActive,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
    Complex.star_def,Fintype.sum_prod_type,Fin.sum_univ_one]
  simp only [crossoverArcAmplitudeNeighborMass,Complex.ofReal_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Adjacent i j
  · simp only [ginibreRingOrdinaryWeight,h,ite_true]
    rw [show conj (Q (j,0) 0)*(1/3)*Q (j,0) 0=(Q (j,0) 0*conj (Q (j,0) 0))/3 by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · simp [ginibreRingOrdinaryWeight,h]

private theorem ringAmplitudeConstraintCovariance_inv_apply
    (Q : Matrix I K ℂ) (hq : ∀ j,Q (j,0) 0≠0) (i : J) :
    (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q)⁻¹ 0 0=
      ((crossoverArcAmplitudeNeighborMass (fun j ↦ Q (j,0) 0) i:ℂ)/3)⁻¹ := by
  let t : ℂ := (crossoverArcAmplitudeNeighborMass (fun j ↦ Q (j,0) 0) i:ℂ)/3
  have ht : t≠0 := div_ne_zero (Complex.ofReal_ne_zero.mpr
    (((sq_pos_of_pos (norm_pos_iff.mpr (hq i))).trans_le
      (sq_norm_le_crossoverArcAmplitudeNeighborMass (fun j ↦ Q (j,0) 0) i)).ne')) (by norm_num)
  have hQ : flagConstraintCovariance (ginibreRingAmplitudeActive i) Q=t • (1:Matrix K K ℂ) := by
    ext a b
    have ha : a=0 := Subsingleton.elim _ _
    have hb : b=0 := Subsingleton.elim _ _
    subst a b
    simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,t] using
      ringAmplitudeConstraintCovariance_apply Q i
  let u := Units.mk0 t ht
  rw [hQ]
  change (u • (1:Matrix K K ℂ))⁻¹ 0 0=t⁻¹
  rw [Matrix.inv_smul' _ u (by simp),inv_one]
  change (↑(u⁻¹):ℂ)*(1:Matrix K K ℂ) 0 0=t⁻¹
  simp [u]

theorem ginibreRingAmplitudeMean_eq_rankOneKernel
    (Q : Matrix I K ℂ) (hq : ∀ j,Q (j,0) 0≠0) (a : J→ℂ) :
    let A := crossoverArcAmplitudeMeanKernel (fun j ↦ Q (j,0) 0)
    (∑ i : J,ginibreRingAmplitudeBlock (k:=1) i*(Q*crossoverRankOneScalarMatrix (a i))*
      ((flagConstraintCovariance (ginibreRingAmplitudeActive i) Q)⁻¹*Qᴴ*ginibreRingAmplitudeActive (k:=1) i))=
      Matrix.diagonal (fun i : I ↦ a i.1)*A.submatrix (fun i : I ↦ i.1) (fun i : I ↦ i.1) := by
  intro A
  ext ⟨i,x⟩ ⟨j,y⟩
  have hx : x=0 := Subsingleton.elim _ _
  have hy : y=0 := Subsingleton.elim _ _
  subst x y
  have h (b : J) : (ginibreRingAmplitudeBlock (k:=1) b*(Q*crossoverRankOneScalarMatrix (a b))*
      ((flagConstraintCovariance (ginibreRingAmplitudeActive b) Q)⁻¹*Qᴴ*ginibreRingAmplitudeActive (k:=1) b))
      (i,0) (j,0)=
      if i=b then Q (i,0) 0*a i*
        (((crossoverArcAmplitudeNeighborMass (fun t ↦ Q (t,0) 0) i:ℂ)/3)⁻¹*
          conj (Q (j,0) 0)*ginibreRingOrdinaryWeight i j) else 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one]
    have hAct (X : Matrix K I ℂ) : (X*ginibreRingAmplitudeActive (k:=1) b) 0 (j,0)=
        X 0 (j,0)*ginibreRingOrdinaryWeight b j := Matrix.mul_diagonal _ _ _ _
    rw [hAct,Matrix.mul_apply (M:=(flagConstraintCovariance (ginibreRingAmplitudeActive b) Q)⁻¹) (N:=Qᴴ),
      Fin.sum_univ_one,ringAmplitudeConstraintCovariance_inv_apply Q hq]
    simp only [ginibreRingAmplitudeBlock,Matrix.diagonal_mul,crossoverRankOneScalarMatrix,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply,Complex.star_def]
    by_cases hb : i=b <;> simp [hb,mul_comm]
  simp only [Matrix.sum_apply,h,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Matrix.diagonal_mul,Matrix.submatrix_apply,A,crossoverArcAmplitudeMeanKernel,Matrix.of_apply]
  by_cases hj : Adjacent i j
  · simp only [ginibreRingOrdinaryWeight,hj,ite_true,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring
  · simp [ginibreRingOrdinaryWeight,hj]

theorem ginibreSpatialProjectedRankOneMean_eq_base_sub_source
    (Q : Matrix I K ℂ) (hq : ∀ j,Q (j,0) 0≠0)
    (L H : Matrix I P ℂ) (a z : J→ℂ) :
    let A := (crossoverArcAmplitudeMeanKernel (fun j ↦ Q (j,0) 0)).submatrix Prod.fst Prod.fst
    let R := Matrix.diagonal (fun i : I ↦ a i.1)*(A-1)
    ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
      Q L H (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1))=
      Lᴴ*R*H-Lᴴ*Matrix.diagonal (fun i : I ↦ z i.1-a i.1)*H := by
  intro A R
  unfold ginibreSpatialProjectedFlagMean
  rw [ginibreRingAmplitudeMean_eq_rankOneKernel Q hq a]
  have hD : Matrix.diagonal (fun i : I ↦ z i.1-a i.1)=
      Matrix.diagonal (fun i : I ↦ z i.1)-Matrix.diagonal (fun i : I ↦ a i.1) :=
    (Matrix.diagonal_sub _ _).symm
  rw [hD]
  dsimp only [R]
  change Lᴴ*(Matrix.diagonal (fun i : I ↦ a i.1)*A-Matrix.diagonal (fun i : I ↦ z i.1))*H=_
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  abel

end NHBandPoisson
