module

public import Mathlib.Analysis.Matrix.Order

/-! A Gaussian row covariance compensates for the shift of its affine
mean along one of its noise columns. -/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem gram_sub_columnOuter_posSemidef (A : Matrix I J ℂ) (j : J) :
    (A*Aᴴ-Matrix.vecMulVec (A.col j) (star (A.col j))).PosSemidef := by
  let B : Matrix I {k : J // k≠j} ℂ := A.submatrix id Subtype.val
  have h : A*Aᴴ-Matrix.vecMulVec (A.col j) (star (A.col j))=B*Bᴴ := by
    ext i k
    simp only [B,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,
      Matrix.sub_apply,Matrix.col_apply,Pi.star_apply,Matrix.submatrix_apply,id_eq]
    have hSum := Finset.sum_erase_add Finset.univ
      (fun l : J ↦ A i l*star (A k l)) (Finset.mem_univ j)
    rw [show (Finset.univ.erase j : Finset J)=Finset.univ.filter (·≠j) by ext l; simp,
      ← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ] at hSum
    rw [← hSum,add_sub_cancel_right]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem compensatedAffineMoment_posSemidef (A : Matrix I J ℂ) (j : J) (m : I → ℂ) (z : ℂ)
    {τ scale : ℝ} (hτ : 0≤τ) (hscale : 2≤scale) (hShift : 2*‖z‖^2≤scale*τ) :
    (scale • (τ • (A*Aᴴ)+Matrix.vecMulVec m (star m))-
      Matrix.vecMulVec (m+z • A.col j) (star (m+z • A.col j))).PosSemidef := by
  let a := A.col j
  let O (x : I → ℂ) := Matrix.vecMulVec x (star x)
  have he : scale • (τ • (A*Aᴴ)+O m)-O (m+z • a)=
      (scale*τ) • (A*Aᴴ-O a)+(scale*τ-2*‖z‖^2) • O a+(scale-2) • O m+O (m-z • a) := by
    ext i k
    simp only [O,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.star_apply,Complex.star_def,
      Complex.real_smul,smul_eq_mul,map_add,map_sub,map_mul,Complex.ofReal_mul,Complex.ofReal_sub]
    have hz : ((‖z‖^2:ℝ):ℂ)=z*conj z := by rw [Complex.ofReal_pow]; exact (Complex.mul_conj' z).symm
    rw [hz]
    norm_num
    ring
  change (scale • (τ • (A*Aᴴ)+O m)-O (m+z • a)).PosSemidef
  rw [he]
  exact (((gram_sub_columnOuter_posSemidef A j).smul (mul_nonneg (by linarith) hτ)).add
    ((Matrix.posSemidef_vecMulVec_self_star a).smul (sub_nonneg.mpr hShift))).add
      ((Matrix.posSemidef_vecMulVec_self_star m).smul (sub_nonneg.mpr hscale)) |>.add
        (Matrix.posSemidef_vecMulVec_self_star (m-z • a))

end NHBandPoisson
