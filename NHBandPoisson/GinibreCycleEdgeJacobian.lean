module

public import NHBandPoisson.GinibreCycleEdgeFrames

/-! The exact compression Jacobian in Lemma 11.31. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "A" l => ((J × Fin l) ⊕ J)
local notation "P" l => (J × Fin (l+1))

def ginibreCycleFrameAdjoint (l : ℕ) (H : Fin (l+1) → Matrix J J ℂ) :
    Matrix (A l) (A l) ℂ :=
  (Matrix.blockDiagonal H)ᴴ.submatrix (ginibreCycleModeEquiv l J) (ginibreCycleModeEquiv l J)

theorem isUnit_det_ginibreCycleFrameAdjoint (l : ℕ) (H : Fin (l+1) → Matrix J J ℂ)
    (hH : ∀ s, IsUnit (H s).det) : IsUnit (ginibreCycleFrameAdjoint l H).det := by
  unfold ginibreCycleFrameAdjoint
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_conjTranspose,Matrix.det_blockDiagonal]
  have h : IsUnit (∏ s, (H s).det) :=
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hH s).ne_zero)
  exact h.star

theorem ginibreCycleNormalGram_eq (l : ℕ)
    (H : Fin (l+1) → Matrix J J ℂ) (hH : ∀ s, IsUnit (H s).det) :
    let V : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    let S := ginibreCycleFrameAdjoint l H
    Vᴴ*S⁻¹*S⁻¹ᴴ*V = (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, (H s*(H s)ᴴ)⁻¹ := by
  let v : Matrix (P l) J ℂ := ginibreConstantSiteFrame l
  let F (s : Fin (l+1)) := H s*(H s)ᴴ
  let B := Matrix.blockDiagonal H
  have hF (s : Fin (l+1)) : IsUnit (F s).det := by
    change IsUnit (H s*(H s)ᴴ).det
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact (hH s).mul (hH s).star
  have hB : (Bᴴ)⁻¹*((Bᴴ)⁻¹)ᴴ=(Matrix.blockDiagonal F)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_conjTranspose,← Matrix.mul_inv_rev]
    simp only [B, F, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  simp only [ginibreCycleNormalColumns,ginibreCycleFrameAdjoint,
    Matrix.inv_submatrix_equiv,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  change (vᴴ*(Bᴴ)⁻¹*((Bᴴ)⁻¹)ᴴ*v).submatrix id id=_
  rw [Matrix.mul_assoc vᴴ,hB,Matrix.submatrix_id_id]
  exact ginibreConstantSiteFrame_compress_inv l F hF

theorem ginibreCycleEdgeCompressionJacobian (l : ℕ)
    (H : Fin (l+1) → Matrix J J ℂ) (hH : ∀ s, IsUnit (H s).det)
    (Q Y : Matrix (A l) (J × Fin l) ℂ) (R : Matrix J J ℂ)
    (hQV : Matrix.fromCols Q (ginibreCycleFrameAdjoint l H*ginibreCycleNormalColumns l)∈
      Matrix.unitaryGroup (A l) ℂ)
    (hYW : Matrix.fromCols Y ((ginibreCycleFrameAdjoint l H)⁻¹ᴴ*ginibreCycleNormalColumns l*R)∈
      Matrix.unitaryGroup (A l) ℂ) :
    let S := ginibreCycleFrameAdjoint l H
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    (‖(Yᴴ*D*Q).det‖^2:ℂ) = ((l+1:ℕ):ℂ)^(2*Fintype.card J) *
      ((((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, (H s*(H s)ᴴ)⁻¹).det := by
  let S := ginibreCycleFrameAdjoint l H
  let G : Matrix (A l) (A l) ℂ := ginibreFlavoredCycleDifference l
  let q : Matrix (A l) (J × Fin l) ℂ := ginibreCycleNonconstantColumns l
  let V : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
  let g := (1:Matrix J J ℂ) ⊗ₖ ginibreCycleDifferenceNonconstant l
  have hS : IsUnit S.det := isUnit_det_ginibreCycleFrameAdjoint l H hH
  have hU : Matrix.fromCols q V∈Matrix.unitaryGroup (A l) ℂ := by
    rw [show Matrix.fromCols q V = ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_mem_unitary l
  have hG : (Matrix.fromCols q V)ᴴ*G*Matrix.fromCols q V=Matrix.fromBlocks g 0 0 0 := by
    rw [show Matrix.fromCols q V = ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_diagonalizes l
  obtain ⟨hGV,hVG⟩ := ginibreKernel_of_split_conjugate G g q V hU hG
  have hn : ‖g.det‖^2=((l+1:ℕ):ℝ)^(2*Fintype.card J) := by
    unfold g
    rw [Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul,norm_pow,
      norm_det_ginibreCycleDifferenceNonconstant,← pow_mul,mul_comm (Fintype.card J) 2]
  dsimp only
  rw [ginibreEdgeCompression_det_normSq G S g q Q Y V R hS hU hG hGV hVG hQV hYW,
    ginibreCycleNormalGram_eq l H hH,← Complex.ofReal_pow,hn,Complex.ofReal_pow,Complex.ofReal_natCast]

end NHBandPoisson
