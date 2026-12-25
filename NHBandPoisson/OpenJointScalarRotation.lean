module

public import NHBandPoisson.OpenSupportedUnitary
public import NHBandPoisson.JointConstraintEntryAction

/-! Transport the block basis change to the scalar coordinates used
by the joint eigenpair chart. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def openScalarBlockDiagonal (hW : 0<W) (hL : 0<L) (U : Fin L → Matrix (Fin W) (Fin W) ℂ) :
    Matrix (Fin (OpenJointScalarCount W L+1)) (Fin (OpenJointScalarCount W L+1)) ℂ :=
  (diagonalBlockMatrix U).submatrix (openJointScalarSiteEquiv W L hW hL) (openJointScalarSiteEquiv W L hW hL)

theorem openScalarBlockDiagonal_star_mul (hW : 0<W) (hL : 0<L)
    (U : Fin L → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b,(U b)ᴴ*U b=1) :
    (openScalarBlockDiagonal hW hL U)ᴴ*openScalarBlockDiagonal hW hL U=1 := by
  unfold openScalarBlockDiagonal
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    diagonalBlockMatrix_conjTranspose_mul U hU,Matrix.submatrix_one_equiv]

noncomputable def openJointScalarRotation (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ) :
    Matrix (JointSupportedEntry (openJointScalarSupport hW hL)) (JointSupportedEntry (openJointScalarSupport hW hL)) ℂ :=
  (openSupportedRotationMatrix V U).submatrix (openJointScalarEntryEquiv hW hL) (openJointScalarEntryEquiv hW hL)

theorem openJointScalarRotation_star_mul (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,V b*(V b)ᴴ=1) (hU : ∀ b,(U b)ᴴ*U b=1) :
    (openJointScalarRotation hW hL V U)ᴴ*openJointScalarRotation hW hL V U=1 := by
  unfold openJointScalarRotation
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    openSupportedRotationMatrix_star_mul V U hV hU,Matrix.submatrix_one_equiv]

theorem jointMatrixOfEntries_mulVec_openJointScalarRotation (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (v : JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) :
    let S := openJointScalarSupport hW hL
    jointMatrixOfEntries S (openJointScalarRotation hW hL V U*ᵥv)=
      (openScalarBlockDiagonal hW hL V)ᴴ*jointMatrixOfEntries S v*openScalarBlockDiagonal hW hL U := by
  intro S
  let e := openJointScalarSiteEquiv W L hW hL
  let d := openJointScalarEntryEquiv hW hL
  let E := openJointScalarEntries hW hL
  have hE (x : OpenDirectedEntry W L → ℂ) : E x=x ∘ d := by
    funext p
    exact piCongrLeft_complex_apply d x p
  obtain ⟨x,rfl⟩ := E.surjective v
  let B := openSupportedRotationMatrix V U
  have hR : openJointScalarRotation hW hL V U*ᵥE x=E (B*ᵥx) := by
    change B.submatrix d d*ᵥE x=_
    rw [hE,Matrix.submatrix_mulVec_equiv]
    have he : (x ∘ d) ∘ d.symm=x := by funext p; simp
    rw [he,hE]
  rw [hR,jointMatrixOfEntries_openJointScalarEntries hW hL,
    jointMatrixOfEntries_openJointScalarEntries hW hL,assembleOpen_mulVec_openSupportedRotation]
  unfold openScalarBlockDiagonal
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

end NHBandPoisson
