module

public import NHBandPoisson.SchurFlagRingSpecialBound
public import NHBandPoisson.GinibreSpecialEdgeVariance
public import NHBandPoisson.RingAmplitudeShares

/-! Row formulas for the constraint Gram and the conditional covariance.
The three-site moment is evaluated before the flavor tensor is added. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ} {K D : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

def ginibreRingBlockRows (W : Matrix I K ℂ) (i : J) : Matrix F K ℂ :=
  W.submatrix (Prod.mk i) id

def ginibreRingAmplitudeFrameFromHeights (H : J → M) : Matrix I F ℂ :=
  fun j a ↦ (H j.1)ᴴ j.2 a

@[simp] theorem ginibreRingBlockRows_amplitudeFrame (H : J → M) (i : J) :
    ginibreRingBlockRows (ginibreRingAmplitudeFrameFromHeights H) i=(H i)ᴴ := rfl

theorem ginibreRingAmplitudeActive_eq_neighbors (hL : 3≤l+1) (i : J) :
    ginibreRingAmplitudeActive (k:=k) i=(1/3:ℂ) •
      (ginibreRingAmplitudeBlock (p i)+ginibreRingAmplitudeBlock i+ginibreRingAmplitudeBlock (n i)) := by
  have h := sum_if_adjacent_eq_neighbors hL i (fun j ↦ ginibreRingAmplitudeBlock (k:=k) j)
  rw [Fin.sum_univ_three] at h
  rw [ginibreRingAmplitudeActive_eq,h]
  simp [cycleNeighbor,add_assoc]

theorem ginibreRingAmplitudeBlock_crossGram
    (U : Matrix I D ℂ) (W : Matrix I K ℂ) (i : J) :
    Uᴴ*ginibreRingAmplitudeBlock i*W=
      (ginibreRingBlockRows U i)ᴴ*ginibreRingBlockRows W i := by
  rw [Matrix.mul_assoc]
  ext a b
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    ginibreRingAmplitudeBlock,Matrix.diagonal_mul,ginibreRingBlockRows,Matrix.submatrix_apply,id_eq]
  simp_rw [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem ginibreRingAmplitudeActive_crossGram (hL : 3≤l+1)
    (U : Matrix I D ℂ) (W : Matrix I K ℂ) (i : J) :
    Uᴴ*ginibreRingAmplitudeActive i*W=(1/3:ℂ) •
      ((ginibreRingBlockRows U (p i))ᴴ*ginibreRingBlockRows W (p i)+
       (ginibreRingBlockRows U i)ᴴ*ginibreRingBlockRows W i+
       (ginibreRingBlockRows U (n i))ᴴ*ginibreRingBlockRows W (n i)) := by
  simp only [ginibreRingAmplitudeActive_eq_neighbors hL,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul,ginibreRingAmplitudeBlock_crossGram]

theorem ginibreRingAmplitudeFrame_constraintGram (hL : 3≤l+1) (H : J → M) (i : J) :
    flagConstraintCovariance (ginibreRingAmplitudeActive i) (ginibreRingAmplitudeFrameFromHeights H)=
      ginibreTripleWeight (H (p i)*(H (p i))ᴴ) (H i*(H i)ᴴ) (H (n i)*(H (n i))ᴴ) := by
  rw [flagConstraintCovariance,ginibreRingAmplitudeActive_crossGram hL]
  simp only [ginibreRingBlockRows_amplitudeFrame,Matrix.conjTranspose_conjTranspose,ginibreTripleWeight]

end NHBandPoisson
