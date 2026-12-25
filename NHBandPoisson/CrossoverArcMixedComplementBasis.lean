module

public import NHBandPoisson.GinibreFlavorBasis

/-! For the rank-one dual determinant at zero test source, the
input and output complement bases may be changed independently. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {P S : Type*} [Fintype P] [DecidableEq P] [Fintype S]
local notation "K" => Matrix P P ℂ

def crossoverArcMixedDualMatrix (D : K) (E B : S→K)
    (ξ : S × (Fin 1 × Fin 1)→ℂ) : Matrix (P⊕P) (P⊕P) ℂ :=
  Matrix.fromBlocks (-D) (-∑ i : S,ξ (i,(0,0)) • E i)
    (∑ i : S,conj (ξ (i,(0,0))) • B i) (-Dᴴ)

theorem det_ginibreDualityFlavorCovarianceMatrix_rankOne_zero
    (D : K) (E B : S→K) (ξ : S × (Fin 1 × Fin 1)→ℂ) :
    (ginibreDualityFlavorCovarianceMatrix D (fun _ : Fin 1 ↦ (0:ℂ)) E B ξ).det=
      (crossoverArcMixedDualMatrix D E B ξ).det := by
  let e₀ : P≃P × Fin 1 := {
    toFun := fun i ↦ (i,0)
    invFun := Prod.fst
    left_inv := fun _ ↦ rfl
    right_inv := fun i ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  let e := e₀.sumCongr e₀
  have h : (ginibreDualityFlavorCovarianceMatrix D (fun _ : Fin 1 ↦ (0:ℂ)) E B ξ).submatrix e e=
      crossoverArcMixedDualMatrix D E B ξ := by
    ext (i|i) (j|j) <;>
      simp [e,e₀,ginibreDualityFlavorCovarianceMatrix,crossoverArcMixedDualMatrix,
        Matrix.blockDiagonal_apply,Matrix.of_apply,Matrix.smul_apply,
        Matrix.sum_apply,smul_eq_mul,mul_comm]
  have he := congrArg Matrix.det h
  rwa [Matrix.det_submatrix_equiv_self] at he

theorem det_crossoverArcMixedDualMatrix_changeBasis
    (D : K) (E B : S→K) (ξ : S × (Fin 1 × Fin 1)→ℂ) (u v : ComplexUnitary P) :
    (crossoverArcMixedDualMatrix (u.valᴴ*D*v.val)
      (fun i ↦ u.valᴴ*E i*u.val) (fun i ↦ v.valᴴ*B i*v.val) ξ).det=
      (crossoverArcMixedDualMatrix D E B ξ).det := by
  let A := Matrix.fromBlocks u.valᴴ 0 0 v.valᴴ
  let C := Matrix.fromBlocks v.val 0 0 u.val
  have h :
      crossoverArcMixedDualMatrix (u.valᴴ*D*v.val)
        (fun i ↦ u.valᴴ*E i*u.val) (fun i ↦ v.valᴴ*B i*v.val) ξ=
      A*crossoverArcMixedDualMatrix D E B ξ*C := by
    unfold A C crossoverArcMixedDualMatrix
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      smul_zero,Finset.sum_const_zero,neg_zero,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hU : u.valᴴ.det*u.val.det=1 := by
    have he := congrArg Matrix.det (complexUnitary_conjTranspose_mul u)
    simpa only [Matrix.det_mul,Matrix.det_one] using he
  have hV : v.valᴴ.det*v.val.det=1 := by
    have he := congrArg Matrix.det (complexUnitary_conjTranspose_mul v)
    simpa only [Matrix.det_mul,Matrix.det_one] using he
  rw [h,Matrix.det_mul,Matrix.det_mul]
  unfold A C
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁]
  calc
    _ = (u.valᴴ.det*u.val.det)*(v.valᴴ.det*v.val.det)*(crossoverArcMixedDualMatrix D E B ξ).det := by ring
    _ = _ := by rw [hU,hV,one_mul,one_mul]

theorem det_ginibreDualityFlavorCovarianceMatrix_rankOne_changeMixedBasis
    (D : K) (E B : S→K) (ξ : S × (Fin 1 × Fin 1)→ℂ) (u v : ComplexUnitary P) :
    (ginibreDualityFlavorCovarianceMatrix (u.valᴴ*D*v.val) (fun _ : Fin 1 ↦ (0:ℂ))
      (fun i ↦ u.valᴴ*E i*u.val) (fun i ↦ v.valᴴ*B i*v.val) ξ).det=
    (ginibreDualityFlavorCovarianceMatrix D (fun _ : Fin 1 ↦ (0:ℂ)) E B ξ).det := by
  rw [det_ginibreDualityFlavorCovarianceMatrix_rankOne_zero,
    det_ginibreDualityFlavorCovarianceMatrix_rankOne_zero,det_crossoverArcMixedDualMatrix_changeBasis]

end NHBandPoisson
