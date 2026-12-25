module

public import NHBandPoisson.GinibreRingFrameEdgeOperator

/-! The spatial covariance on each conditioned row is the compression of
its two-edge operator. Tensoring with the angular block commutes with
that compression and with summation over the cycle. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ} {C : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

def ginibreRingPairEdgeRows (i : J) : Matrix (F⊕F) I ℂ :=
  Matrix.fromRows (ginibreRingBlockRows (1:Matrix I I ℂ) (p i))
    (ginibreRingBlockRows (1:Matrix I I ℂ) i)

theorem ginibreRingPairEdgeRows_mul (i : J) (W : Matrix I C ℂ) :
    ginibreRingPairEdgeRows i*W=Matrix.fromRows (ginibreRingBlockRows W (p i)) (ginibreRingBlockRows W i) := by
  unfold ginibreRingPairEdgeRows
  rw [Matrix.fromRows_mul]
  have h (j : J) : ginibreRingBlockRows (1:Matrix I I ℂ) j*W=ginibreRingBlockRows W j := by
    unfold ginibreRingBlockRows
    simpa only [Matrix.submatrix_id_id,Matrix.one_mul] using
      (Matrix.submatrix_mul (1:Matrix I I ℂ) W (Prod.mk j) id id Function.bijective_id).symm
  rw [h,h]

set_option maxHeartbeats 2400000 in
theorem ginibreRingAmplitudeCovariance_eq_difference (hL : 3≤l+1) (H : J → M)
    (hH : ∀ j, IsUnit (H j).det) {c : ℂ} (hc : c≠0) (i : J)
    (hS : IsUnit (ginibreFrameSmoothedMass n H i).det) :
    let A := c • ginibreRingAmplitudeFrameFromHeights H
    let D := ginibreRingFrameDifference H
    let R := ginibreRingPairEdgeRows (k:=k) i
    let B := ginibreLocalSpecialEdgeCovariance ((H i)⁻¹*H (p i)) ((H i)⁻¹*H (n i))
    flagRowResidualCovariance (ginibreRingAmplitudeActive i) A=Dᴴ*(Rᴴ*B*R)*D := by
  intro A D R B
  have hGram : IsUnit (flagConstraintCovariance (ginibreRingAmplitudeActive i)
      (ginibreRingAmplitudeFrameFromHeights H)).det := by
    rw [ginibreRingAmplitudeFrame_constraintGram hL]
    exact hS
  dsimp only [A]
  rw [flagRowResidualCovariance_smul_frame _ _ hc hGram]
  have h := ginibreRingAmplitudeFrame_conditionalEdgeForm hL H hH (1 : Matrix I I ℂ) i hS
  dsimp only at h
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at h
  have hR : R*D=Matrix.fromRows
      (ginibreFrameEdgeDiff n H (ginibreRingBlockRows (1:Matrix I I ℂ)) (p i))
      (ginibreFrameEdgeDiff n H (ginibreRingBlockRows (1:Matrix I I ℂ)) i) := by
    dsimp only [R]
    rw [ginibreRingPairEdgeRows_mul]
    have he (j : J) := ginibreRingFrameDifference_rows_mul H hH (1:Matrix I I ℂ) j
    simp only [Matrix.mul_one] at he
    dsimp only [D]
    rw [he (p i),he i]
  change flagRowResidualCovariance (ginibreRingAmplitudeActive i) (ginibreRingAmplitudeFrameFromHeights H)=_
  calc
    _ = (R*D)ᴴ*B*(R*D) := by
      rw [hR]
      simpa only [ginibreFrameEdgeDiff,Matrix.conjTranspose_nonsing_inv] using h
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end NHBandPoisson
