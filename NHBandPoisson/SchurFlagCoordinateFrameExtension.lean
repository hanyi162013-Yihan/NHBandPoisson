module

public import NHBandPoisson.UnitaryRowFrameExtension
public import NHBandPoisson.SchurFlagComplementSplit

/-! Extending a flag inside its amplitude coordinates and adjoining the ordinary coordinate basis. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I O P : Type*} [Fintype I] [Fintype P] [Fintype O]
  [DecidableEq I] [DecidableEq O] [DecidableEq P] {k : ℕ}

omit [Fintype P] [Fintype O] [DecidableEq O] in
theorem exists_schurFlagAmplitudeComplement
    (e : Fin k ⊕ P ≃ I) (Q : Matrix I (Fin k) ℂ) (hQ : Qᴴ*Q=1) :
    ∃ U : Matrix I P ℂ, (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1 := by
  let E : Fin k ↪ I := ⟨fun i ↦ e (.inl i),e.injective.comp Sum.inl_injective⟩
  obtain ⟨V,hV⟩ := exists_unitaryRowFrame_eq E Qᴴ
    (by rw [Matrix.conjTranspose_conjTranspose,hQ])
  let A := V.valᴴ
  let U := A.submatrix id (fun j : P ↦ e (.inr j))
  have hCols : Matrix.fromCols Q U = A.submatrix id e := by
    ext i (j|j)
    · have h := congrFun (congrFun hV j) i
      change V.val (e (.inl j)) i = star (Q i j) at h
      change Q i j = star (V.val (e (.inl j)) i)
      rw [h,star_star]
    · rfl
  refine ⟨U,?_⟩
  rw [hCols,Matrix.conjTranspose_submatrix]
  simp only [A,Matrix.conjTranspose_conjTranspose]
  simpa only [Equiv.coe_refl,complexUnitary_mul_conjTranspose,Matrix.submatrix_one_equiv] using
    (Matrix.submatrix_mul_equiv V.val V.valᴴ e (Equiv.refl I) e)

omit [Fintype P] [DecidableEq I] in
theorem schurFlagCoordinateComplement_frameGram
    (Q : Matrix I (Fin k) ℂ) (U : Matrix I P ℂ)
    (h : (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1) :
    let Q' := Matrix.fromRows Q (0 : Matrix O (Fin k) ℂ)
    let U' : Matrix (I ⊕ O) (P ⊕ O) ℂ := schurFlagCoordinateComplement U
    (Matrix.fromCols Q' U')ᴴ * Matrix.fromCols Q' U' = 1 := by
  let A := Matrix.fromCols Q U
  let W := Matrix.fromCols (Matrix.fromRows Q (0 : Matrix O (Fin k) ℂ))
    (schurFlagCoordinateComplement U : Matrix (I ⊕ O) (P ⊕ O) ℂ)
  let e : (Fin k ⊕ P) ⊕ O ≃ Fin k ⊕ (P ⊕ O) := Equiv.sumAssoc _ _ _
  have hW : W.submatrix id e = Matrix.fromBlocks A 0 0 (1 : Matrix O O ℂ) := by
    ext (i|i) ((j|j)|j) <;> rfl
  have hWW : (Wᴴ*W).submatrix e e = 1 := by
    rw [Matrix.submatrix_mul Wᴴ W e (Equiv.refl (I ⊕ O)) e (Equiv.refl _).bijective]
    simp only [Equiv.coe_refl,← Matrix.conjTranspose_submatrix,hW,Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add,A,h]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  change Wᴴ*W = 1
  have h' := congrArg (fun T : Matrix ((Fin k ⊕ P) ⊕ O) ((Fin k ⊕ P) ⊕ O) ℂ ↦
    T.submatrix e.symm e.symm) hWW
  simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id,
    Matrix.submatrix_one_equiv] using h'

end NHBandPoisson
