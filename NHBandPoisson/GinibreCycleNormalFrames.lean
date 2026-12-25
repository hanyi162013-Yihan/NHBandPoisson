module

public import NHBandPoisson.GinibreCycleEdgeJacobian
public import NHBandPoisson.UnitaryRowFrameExtension
public import NHBandPoisson.ComplexKernelGaussian

/-! Orthonormal site and edge normal frames exist for the normalized frame masses. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "A" l => ((J × Fin l) ⊕ J)

theorem exists_ginibreUnitaryColumnComplement (V : Matrix (I ⊕ J) J ℂ)
    (hV : Vᴴ*V=1) :
    ∃ Q : Matrix (I ⊕ J) I ℂ, Matrix.fromCols Q V∈Matrix.unitaryGroup (I ⊕ J) ℂ := by
  let e : J ↪ I ⊕ J := ⟨Sum.inr,Sum.inr_injective⟩
  obtain ⟨u,hu⟩ := exists_unitaryRowFrame_eq e Vᴴ (by
    rw [Matrix.conjTranspose_conjTranspose,hV])
  let Q := u.valᴴ.submatrix id Sum.inl
  have hf : Matrix.fromCols Q V=u.valᴴ := by
    ext i (j|j)
    · rfl
    · have h := congrFun (congrFun hu j) i
      change u.val (.inr j) i=star (V i j) at h
      change V i j=star (u.val (.inr j) i)
      rw [h,star_star]
  refine ⟨Q,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (Matrix.fromCols Q V)ᴴ*Matrix.fromCols Q V=1
  rw [hf,Matrix.conjTranspose_conjTranspose]
  exact Unitary.mul_star_self_of_mem u.property

theorem ginibreCycleNormalColumns_compress (l : ℕ) (F : Fin (l+1) → Matrix J J ℂ) :
    let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    vᴴ*(Matrix.blockDiagonal F).submatrix (ginibreCycleModeEquiv l J)
      (ginibreCycleModeEquiv l J)*v =
        (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ i, F i := by
  simp only [ginibreCycleNormalColumns,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,ginibreConstantSiteFrame_compress]

theorem ginibreCycleNormalColumns_gram (l : ℕ) :
    let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    vᴴ*v=1 := by
  have h := ginibreCycleNormalColumns_compress l (fun _ ↦ (1:Matrix J J ℂ))
  have hI : Matrix.blockDiagonal (fun _ : Fin (l+1) ↦ (1:Matrix J J ℂ))=1 :=
    Matrix.blockDiagonal_one
  dsimp only at h ⊢
  rw [hI,Matrix.submatrix_one_equiv,Matrix.mul_one] at h
  have hSum : (∑ _ : Fin (l+1), (1:Matrix J J ℂ))=((l+1:ℕ):ℝ) • (1:Matrix J J ℂ) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [h,hSum,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

theorem exists_ginibreCyclePairedNormalFrames (l : ℕ)
    (H : Fin (l+1) → Matrix J J ℂ) (hH : ∀ s, IsUnit (H s).det)
    (hF : (∑ s, H s*(H s)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix J J ℂ)) :
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    ∃ Q Y : Matrix (A l) (J × Fin l) ℂ, ∃ R : Matrix J J ℂ,
      Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup (A l) ℂ ∧
      Matrix.fromCols Y (S⁻¹ᴴ*v*R)∈Matrix.unitaryGroup (A l) ℂ := by
  let S := ginibreCycleFrameAdjoint l H
  let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
  let e := ginibreCycleModeEquiv l J
  have hS : IsUnit S.det := isUnit_det_ginibreCycleFrameAdjoint l H hH
  have hV : (S*v)ᴴ*(S*v)=1 := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc (vᴴ*Sᴴ) S v,
      Matrix.mul_assoc vᴴ Sᴴ S]
    have hm : Sᴴ*S=(Matrix.blockDiagonal (fun s ↦ H s*(H s)ᴴ)).submatrix e e := by
      simp only [S,ginibreCycleFrameAdjoint,e,Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_conjTranspose,Matrix.submatrix_mul_equiv,
        Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    rw [hm,show vᴴ*(Matrix.blockDiagonal (fun s ↦ H s*(H s)ᴴ)).submatrix e e*v=_
      from ginibreCycleNormalColumns_compress l _,hF,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  obtain ⟨Q,hQ⟩ := exists_ginibreUnitaryColumnComplement (S*v) hV
  let B := S⁻¹ᴴ*v
  have hLeft : (vᴴ*Sᴴ)*B=1 := by
    have hs : Sᴴ*S⁻¹ᴴ=1 := by
      rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hS,Matrix.conjTranspose_one]
    change (vᴴ*Sᴴ)*(S⁻¹ᴴ*v)=1
    rw [← Matrix.mul_assoc (vᴴ*Sᴴ) S⁻¹ᴴ v,Matrix.mul_assoc vᴴ Sᴴ S⁻¹ᴴ,hs,Matrix.mul_one]
    exact ginibreCycleNormalColumns_gram l
  have hi : Function.Injective B.mulVec := by
    intro x y h
    have hh := congrArg (fun z ↦ (vᴴ*Sᴴ) *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hLeft,Matrix.one_mulVec] using hh
  have hGram : (Bᴴ*B).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self B hi).isUnit).ne_zero
  obtain ⟨W,T,hW,hWT,_,hT⟩ := exists_orthonormal_column_factor B hGram
  obtain ⟨Y,hY⟩ := exists_ginibreUnitaryColumnComplement W hW
  have hW' : B*T⁻¹=W := by
    rw [← hWT,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT),Matrix.mul_one]
  exact ⟨Q,Y,T⁻¹,hQ,hW' ▸ hY⟩

end NHBandPoisson
