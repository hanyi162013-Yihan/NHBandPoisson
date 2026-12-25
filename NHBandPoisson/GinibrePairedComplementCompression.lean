module

public import NHBandPoisson.GinibreResidualGradeCompression
public import NHBandPoisson.UnitaryHaarSymmetries

/-! The paired site and edge compression is a trailing unitary minor,
with normal dimension equal to two copies of the flavor-space dimension. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def ginibrePairedComplementOrder (P N : Type*) : ((N⊕N)⊕(P⊕P)) ≃ ((P⊕N)⊕(P⊕N)) where
  toFun
    | .inl (.inl i) => .inl (.inr i)
    | .inl (.inr i) => .inr (.inr i)
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr i) => .inr (.inl i)
  invFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr i) => .inl (.inl i)
    | .inr (.inl i) => .inr (.inr i)
    | .inr (.inr i) => .inl (.inr i)
  left_inv := by rintro ((i|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|i)|(i|i)) <;> rfl

variable {P N V : Type*} [Fintype P] [Fintype N] [Fintype V]
  [DecidableEq P] [DecidableEq N] [DecidableEq V]

theorem exists_ginibrePairedComplement_unitary_minor
    (e : P⊕N ≃ V) (Q Y : Matrix (P⊕N) P ℂ) (U S : Matrix (P⊕N) N ℂ)
    (hU : Matrix.fromCols Q U∈Matrix.unitaryGroup (P⊕N) ℂ)
    (hS : Matrix.fromCols Y S∈Matrix.unitaryGroup (P⊕N) ℂ) :
    let E := Equiv.sumCongr e e
    let E₀ := (ginibrePairedComplementOrder P N).trans E
    let C := Matrix.fromBlocks Q 0 0 Y
    ∃ T : ComplexUnitary (V⊕V), ∀ A : Matrix (V⊕V) (V⊕V) ℂ,
      (T.valᴴ*A*T.val).submatrix (E₀ ∘ Sum.inr) (E₀ ∘ Sum.inr)=
        Cᴴ*(A.submatrix E E)*C := by
  intro E E₀ C
  let W := Matrix.fromBlocks (Matrix.fromCols Q U) 0 0 (Matrix.fromCols Y S)
  have hW : Wᴴ*W=1 := by
    simp only [W,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
      show (Matrix.fromCols Q U)ᴴ*Matrix.fromCols Q U=1 from Unitary.star_mul_self_of_mem hU,
      show (Matrix.fromCols Y S)ᴴ*Matrix.fromCols Y S=1 from Unitary.star_mul_self_of_mem hS,
      Matrix.fromBlocks_one]
  let T := W.submatrix E.symm E.symm
  have hT : Tᴴ*T=1 := by
    simp only [T,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hW,Matrix.submatrix_one_equiv]
  refine ⟨⟨T,Matrix.mem_unitaryGroup_iff'.mpr hT⟩,?_⟩
  intro A
  let p : (P⊕P) → ((P⊕N)⊕(P⊕N)) := ginibrePairedComplementOrder P N ∘ Sum.inr
  have hC : W.submatrix id p=C := by
    ext (i|i) (j|j) <;> rfl
  have hK : (Tᴴ*A*T).submatrix E E=Wᴴ*A.submatrix E E*W := by
    have hT₀ : T.submatrix E E=W := by
      simp only [T,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id]
    rw [Matrix.submatrix_mul _ _ E E E E.bijective,Matrix.submatrix_mul _ _ E E E E.bijective,
      ← Matrix.conjTranspose_submatrix,hT₀]
  change (Tᴴ*A*T).submatrix (E ∘ p) (E ∘ p)=_
  rw [← Matrix.submatrix_submatrix,hK,Matrix.submatrix_mul _ _ p id p Function.bijective_id,
    Matrix.submatrix_mul _ _ p id id Function.bijective_id,
    ← Matrix.conjTranspose_submatrix,Matrix.submatrix_id_id,hC]

end NHBandPoisson
