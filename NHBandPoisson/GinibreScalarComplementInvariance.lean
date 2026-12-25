module

public import NHBandPoisson.GinibreSpecialCompressionFactor

/-! A scalar site determinant depends only on the complementary subspace.
This permits the complement supplied by the flag integral to be used
in the Jacobi identity. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq P] [DecidableEq Q]

theorem ginibreSpecialSiteCompressed_submatrix_cols (B Θ K D : Matrix I I ℂ) (a : ℂ)
    (U : Matrix I P ℂ) (e : Q ≃ P) :
    ginibreSpecialSiteCompressed B Θ K D a (U.submatrix id e) =
      (ginibreSpecialSiteCompressed B Θ K D a U).submatrix (e.sumCongr e) (e.sumCongr e) := by
  have hc (X : Matrix I I ℂ) :
      (U.submatrix id e)ᴴ*X*(U.submatrix id e)=(Uᴴ*X*U).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
  simp only [ginibreSpecialSiteCompressed,hc]
  ext (i|i) (j|j) <;> rfl

theorem det_ginibreSpecialSiteCompressed_submatrix (B Θ K D : Matrix I I ℂ) (a : ℂ)
    (U : Matrix I P ℂ) (e : Q ≃ P) :
    (ginibreSpecialSiteCompressed B Θ K D a (U.submatrix id e)).det =
      (ginibreSpecialSiteCompressed B Θ K D a U).det := by
  rw [ginibreSpecialSiteCompressed_submatrix_cols,Matrix.det_submatrix_equiv_self]

theorem ginibreSpecialSiteCompressed_submatrix_rows {K₀ : Type*}
    [Fintype K₀] [DecidableEq K₀]
    (B Θ K D : Matrix I I ℂ) (a : ℂ) (U : Matrix I P ℂ) (e : K₀ ≃ I) :
    ginibreSpecialSiteCompressed (B.submatrix e e) (Θ.submatrix e e) (K.submatrix e e)
      (D.submatrix e e) a (U.submatrix e id)=ginibreSpecialSiteCompressed B Θ K D a U := by
  have h (X : Matrix I I ℂ) :
      Uᴴ.submatrix id e*X.submatrix e e*(U.submatrix e id)=Uᴴ*X*U := by
    rw [Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  simp only [ginibreSpecialSiteCompressed,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_id_id,h]

theorem det_ginibreSpecialSiteCompressed_eq_of_projector
    (B Θ K D : Matrix I I ℂ) (a : ℂ)
    (U V : Matrix I P ℂ) (hV : Vᴴ*V=1) (hP : U*Uᴴ=V*Vᴴ) :
    (ginibreSpecialSiteCompressed B Θ K D a U).det =
      (ginibreSpecialSiteCompressed B Θ K D a V).det := by
  let T := Uᴴ*V
  have hT : U*T=V := by
    change U*(Uᴴ*V)=V
    rw [← Matrix.mul_assoc,hP,Matrix.mul_assoc,hV,Matrix.mul_one]
  have hTT : Tᴴ*T=1 := by
    calc
      _ = Vᴴ*(U*T) := by
        simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = 1 := by rw [hT,hV]
  let R := Matrix.fromBlocks T 0 0 T
  have hR : Rᴴ*R=1 := by
    simp only [R,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,hTT,Matrix.fromBlocks_one]
  have heq : ginibreSpecialSiteCompressed B Θ K D a V =
      Rᴴ*ginibreSpecialSiteCompressed B Θ K D a U*R := by
    rw [← hT]
    simp only [ginibreSpecialSiteCompressed,R,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.smul_mul,Matrix.mul_smul,smul_zero,add_zero,zero_add,Matrix.mul_assoc]
  have hd : Rᴴ.det*R.det=1 := by rw [← Matrix.det_mul,hR,Matrix.det_one]
  rw [heq,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hd,one_mul]

end NHBandPoisson
