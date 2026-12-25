module

public import NHBandPoisson.OpenJointBranchArea
public import NHBandPoisson.BlockUnitary
public import NHBandPoisson.ComplexKernelGaussian

/-! Independent changes of left and right block basis are unitary on
the coordinates of the supported open matrix entries. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Kronecker ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

abbrev OpenActiveBlockPair (L : ℕ) := {p : Fin L × Fin L // OpenAdjacent p.1 p.2}

def openEntryBlockIndexEquiv (W L : ℕ) :
    OpenDirectedEntry W L ≃ (Fin W × Fin W) × OpenActiveBlockPair L where
  toFun p := ((p.val.2.2,p.val.1.2),⟨(p.val.1.1,p.val.2.1),p.property⟩)
  invFun p := ⟨((p.2.val.1,p.1.2),(p.2.val.2,p.1.1)),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def openEntryLocalRotation (V U : Fin L → Matrix (Fin W) (Fin W) ℂ) (b : OpenActiveBlockPair L) :
    Matrix (Fin W × Fin W) (Fin W × Fin W) ℂ :=
  (U b.val.2)ᵀ ⊗ₖ (V b.val.1)ᴴ

noncomputable def openSupportedRotationMatrix (V U : Fin L → Matrix (Fin W) (Fin W) ℂ) :
    Matrix (OpenDirectedEntry W L) (OpenDirectedEntry W L) ℂ :=
  (Matrix.blockDiagonal (openEntryLocalRotation V U)).submatrix
    (openEntryBlockIndexEquiv W L) (openEntryBlockIndexEquiv W L)

theorem openEntryLocalRotation_star_mul (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,V b*(V b)ᴴ=1) (hU : ∀ b,(U b)ᴴ*U b=1) (b : OpenActiveBlockPair L) :
    (openEntryLocalRotation V U b)ᴴ*openEntryLocalRotation V U b=1 := by
  have hT : ((U b.val.2)ᵀ)ᴴ*(U b.val.2)ᵀ=1 :=
    mul_eq_one_comm.mp (transpose_mul_conjTranspose_eq_one _ (hU _))
  unfold openEntryLocalRotation
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_conjTranspose,
    hV,hT,Matrix.one_kronecker_one]

theorem openSupportedRotationMatrix_star_mul (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,V b*(V b)ᴴ=1) (hU : ∀ b,(U b)ᴴ*U b=1) :
    (openSupportedRotationMatrix V U)ᴴ*openSupportedRotationMatrix V U=1 := by
  unfold openSupportedRotationMatrix
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul]
  have h : (fun b ↦ (openEntryLocalRotation V U b)ᴴ*openEntryLocalRotation V U b)=1 :=
    funext (openEntryLocalRotation_star_mul V U hV hU)
  rw [h,Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

theorem assembleOpen_mulVec_openSupportedRotation (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (x : OpenDirectedEntry W L → ℂ) :
    assembleOpen (openSupportedRotationMatrix V U*ᵥx)=
      (diagonalBlockMatrix V)ᴴ*assembleOpen x*diagonalBlockMatrix U := by
  let e := openEntryBlockIndexEquiv W L
  let M := Matrix.blockDiagonal (openEntryLocalRotation V U)
  have hR : openSupportedRotationMatrix V U*ᵥx=(M*ᵥ(x ∘ e.symm)) ∘ e :=
    Matrix.submatrix_mulVec_equiv M x e e
  ext i j
  obtain ⟨b,r⟩ := i
  obtain ⟨c,s⟩ := j
  have hRhs : ((diagonalBlockMatrix V)ᴴ*assembleOpen x*diagonalBlockMatrix U) (b,r) (c,s)=
      ((V b)ᴴ*extractBlock (assembleOpen x) b c*U c) r s := by
    rw [diagonalBlockMatrix_conjTranspose]
    change extractBlock (_*_*_) b c r s=_
    rw [extractBlock_mul_diagonalBlockMatrix,extractBlock_diagonalBlockMatrix_mul]
  rw [hRhs]
  by_cases h : OpenAdjacent b c
  · let d : OpenActiveBlockPair L := ⟨(b,c),h⟩
    let A := extractBlock (assembleOpen x) b c
    have he : (fun a : Fin W × Fin W ↦ x (e.symm (a,d)))=A.vec := by
      funext a
      simp [A,extractBlock,assembleOpen,h,Matrix.vec, e,openEntryBlockIndexEquiv,d]
    have hB : (M*ᵥ(x ∘ e.symm)) ((s,r),d)=
        (openEntryLocalRotation V U d*ᵥA.vec) (s,r) := by
      rw [← he]
      unfold M
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply',
        ite_mul,zero_mul,Function.comp_apply,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    change (if h' : OpenAdjacent b c then (openSupportedRotationMatrix V U*ᵥx) ⟨((b,r),(c,s)),h'⟩
      else 0)=_
    rw [dite_eq_left h,hR]
    change (M*ᵥ(x ∘ e.symm)) ((s,r),d)=_
    rw [hB]
    unfold openEntryLocalRotation
    rw [Matrix.kronecker_mulVec_vec,Matrix.transpose_transpose]
    rfl
  · have hA : extractBlock (assembleOpen x) b c=0 := by ext i j; simp [extractBlock,assembleOpen,h]
    rw [hA,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
    simp [assembleOpen,h]

end NHBandPoisson
