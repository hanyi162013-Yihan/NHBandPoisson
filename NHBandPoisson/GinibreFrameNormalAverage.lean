module

public import NHBandPoisson.GinibreCycleEdgeDeterminant

/-! The constant-mode compression of a site diagonal is the site average. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

def ginibreConstantSiteFrame (l : ℕ) : Matrix (J × Fin (l+1)) J ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ) * (1:Matrix J J ℂ) i.1 j

theorem ginibreConstantSiteFrame_compress (l : ℕ) (F : Fin (l+1) → Matrix J J ℂ) :
    (ginibreConstantSiteFrame l)ᴴ*Matrix.blockDiagonal F*ginibreConstantSiteFrame l =
      (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, F s := by
  let c : ℝ := (Real.sqrt ((l+1:ℕ):ℝ))⁻¹
  let v : Matrix (J × Fin (l+1)) J ℂ := ginibreConstantSiteFrame l
  have hC : c^2=(((l+1:ℕ):ℝ))⁻¹ := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  have hV (i : J) (s : Fin (l+1)) (j : J) :
      v (i,s) j=if i=j then (c:ℂ) else 0 := by
    simp [v,ginibreConstantSiteFrame,Matrix.one_apply,c]
  have hMul : Matrix.blockDiagonal F*v = Matrix.of (fun i j ↦ (c:ℂ)*F i.2 i.1 j) := by
    ext ⟨i,s⟩ j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single j]
    · simp only [hV,ite_true,Matrix.blockDiagonal_apply,Matrix.of_apply]
      rw [Finset.sum_eq_single s]
      · simp [mul_comm]
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
    · intro k _ hk
      simp [hV,hk]
    · simp
  change vᴴ*Matrix.blockDiagonal F*v=_
  rw [Matrix.mul_assoc,hMul]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp only [Matrix.conjTranspose_apply,hV,ite_true,Complex.star_def,Complex.conj_ofReal,
      Matrix.of_apply,Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul,← mul_assoc]
    rw [← Finset.mul_sum,← pow_two,← Complex.ofReal_pow,hC]
  · intro k _ hk
    simp [Matrix.conjTranspose_apply,hV,hk]
  · simp

theorem ginibreConstantSiteFrame_compress_inv (l : ℕ)
    (F : Fin (l+1) → Matrix J J ℂ) (hF : ∀ s, IsUnit (F s).det) :
    (ginibreConstantSiteFrame l)ᴴ*(Matrix.blockDiagonal F)⁻¹*ginibreConstantSiteFrame l =
      (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, (F s)⁻¹ := by
  have hInv : (Matrix.blockDiagonal F)⁻¹=Matrix.blockDiagonal (fun s ↦ (F s)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv _ (hF _)]
    exact Matrix.blockDiagonal_one
  rw [hInv,ginibreConstantSiteFrame_compress]

end NHBandPoisson
