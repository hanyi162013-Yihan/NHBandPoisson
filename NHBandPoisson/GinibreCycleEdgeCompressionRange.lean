module

public import NHBandPoisson.GinibreCycleSpecialJacobi

/-! The edge normal annihilates the conjugated difference, and the
site and edge complements therefore give the range factorization
used by the residual interpolation. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "A" l => ((J×Fin l)⊕J)

theorem ginibreCycleFrameDifference_range_compression
    (l : ℕ) (H : Fin (l+1) → Matrix J J ℂ) (hH : ∀ s, IsUnit (H s).det)
    (Q Y : Matrix (A l) (J×Fin l) ℂ) (R : Matrix J J ℂ) :
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let W := S⁻¹ᴴ*v*R
    Matrix.fromCols Y W∈Matrix.unitaryGroup (A l) ℂ → D*Q=Y*(Yᴴ*D*Q) := by
  intro S v D W hY
  let G : Matrix (A l) (A l) ℂ := ginibreFlavoredCycleDifference l
  let q : Matrix (A l) (J×Fin l) ℂ := ginibreCycleNonconstantColumns l
  let g := (1:Matrix J J ℂ) ⊗ₖ ginibreCycleDifferenceNonconstant l
  have hU : Matrix.fromCols q v∈Matrix.unitaryGroup (A l) ℂ := by
    rw [show Matrix.fromCols q v=ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_mem_unitary l
  have hG : (Matrix.fromCols q v)ᴴ*G*Matrix.fromCols q v=Matrix.fromBlocks g 0 0 0 := by
    rw [show Matrix.fromCols q v=ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_diagonalizes l
  have hv := (ginibreKernel_of_split_conjugate G g q v hU hG).2
  have hWD : Wᴴ*D=0 := by
    simp only [W,D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Rᴴ*(vᴴ*(S⁻¹*S)*G)*S⁻¹ := by simp only [G,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_ginibreCycleFrameAdjoint l H hH),
        Matrix.mul_one,hv,Matrix.mul_zero,Matrix.zero_mul]
  have hP : Y*Yᴴ+W*Wᴴ=1 := by
    have h : Matrix.fromCols Y W*(Matrix.fromCols Y W)ᴴ=1 := Unitary.mul_star_self_of_mem hY
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at h
  calc
    _ = (Y*Yᴴ+W*Wᴴ)*D*Q := by rw [hP,Matrix.one_mul]
    _ = _ := by rw [Matrix.add_mul,Matrix.mul_assoc W Wᴴ D,hWD,Matrix.mul_zero,add_zero]
                simp only [Matrix.mul_assoc]

end NHBandPoisson
