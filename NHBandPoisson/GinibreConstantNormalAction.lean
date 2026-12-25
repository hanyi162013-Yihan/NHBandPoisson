module

public import NHBandPoisson.GinibreRingSpecialJacobi

/-! A spatially constant internal matrix acts on the normal columns
through its internal action in cyclic mode coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem ginibreBlockDiagonal_constant_mul_normal (l : ℕ) (C : Matrix X X ℂ) :
    (Matrix.blockDiagonal (fun _ : Fin (l+1) ↦ C))*(ginibreConstantSiteFrame l)=
      (ginibreConstantSiteFrame l)*C := by
  ext ⟨x,i⟩ y
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply,ginibreConstantSiteFrame,Matrix.of_apply,Matrix.one_apply,
    ite_mul,mul_ite,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true]
  rw [Finset.sum_eq_single y (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp only [if_pos rfl,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm (C x y) (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)

theorem ginibreBlockDiagonal_constant_mul_cycleNormal (l : ℕ) (C : Matrix X X ℂ) :
    let e := ginibreCycleModeEquiv l X
    let v := ginibreCycleNormalColumns (J:=X) l
    (Matrix.blockDiagonal (fun _ : Fin (l+1) ↦ C)).submatrix e e*v=v*C := by
  intro e v
  let V := ginibreConstantSiteFrame (J:=X) l
  let B := Matrix.blockDiagonal (fun _ : Fin (l+1) ↦ C)
  have h : (B.submatrix e e)*(V.submatrix e (Equiv.refl X))=
      (B*V).submatrix e (Equiv.refl X) := Matrix.submatrix_mul_equiv B V e e (Equiv.refl X)
  change B.submatrix e e*(V.submatrix e (Equiv.refl X))=V.submatrix e (Equiv.refl X)*C
  rw [h,show B*V=V*C from ginibreBlockDiagonal_constant_mul_normal l C]
  rw [← Matrix.submatrix_mul_equiv V C e (Equiv.refl X) (Equiv.refl X)]
  rfl

variable {l k : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "A" => (P×Fin l)⊕P
local notation "M" => Matrix F F ℂ

theorem ginibreRingConstantFlavorUnitary_mul_cycleNormal (u : ComplexUnitary F) :
    let e := ginibreCycleModeToRingIndex l P
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    let C := (1:M) ⊗ₖ u.val
    (ginibreRingSiteFlavorUnitary (fun _ : J ↦ u)).val.submatrix e e*v=v*C := by
  intro e v C
  let p := ginibreCycleModeEquiv l P
  have he : e=p.trans (Equiv.prodComm P J) := rfl
  have hMat : (ginibreRingSiteFlavorUnitary (fun _ : J ↦ u)).val.submatrix e e=
      (Matrix.blockDiagonal (fun _ : J ↦ C)).submatrix p p := by
    ext i j
    rcases hi : p i with ⟨⟨c,d⟩,s⟩
    rcases hj : p j with ⟨⟨f,g⟩,t⟩
    simp only [Matrix.submatrix_apply,he,Equiv.trans_apply,hi,hj,Equiv.prodComm_apply,
      ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      Matrix.blockDiagonal_apply,Matrix.ite_apply,Matrix.zero_apply,Prod.mk.injEq,C,
      Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
    by_cases hs : s=t <;> by_cases hc : c=f <;> simp [hs,hc]
  rw [hMat]
  exact ginibreBlockDiagonal_constant_mul_cycleNormal l C

end NHBandPoisson
