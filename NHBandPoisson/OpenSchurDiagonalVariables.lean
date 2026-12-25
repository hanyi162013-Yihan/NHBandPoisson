module

public import NHBandPoisson.OpenSchurProduct
public import NHBandPoisson.DenseBlockSpecialization

/-! Each successive diagonal inverse uses a fresh Gaussian block plus
a shift depending only on the exterior of that block. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openAddDiagonal (A : BandMatrix W n) (Y : Fin n → BandMatrix W 1) : BandMatrix W n :=
  A+diagonalBlockMatrix (fun j ↦ extractBlock (Y j) 0 0)

theorem openTailMatrix_addDiagonal (A : BandMatrix W (n+1)) (Y : Fin (n+1) → BandMatrix W 1) :
    openTailMatrix (openAddDiagonal A Y)=openAddDiagonal (openTailMatrix A) (fun j ↦ Y j.succ) := by
  ext i j
  simp only [openTailMatrix,openAddDiagonal,Matrix.submatrix_apply,Matrix.add_apply,diagonalBlockMatrix,
    openTailSite,Matrix.of_apply,Fin.succ_inj]

theorem openPathSupportedMatrix_addDiagonal {A : BandMatrix W n} (hA : openPathSupportedMatrix A)
    (Y : Fin n → BandMatrix W 1) : openPathSupportedMatrix (openAddDiagonal A Y) := by
  intro i j h
  have hne : i.1≠j.1 := fun hEq ↦ h (Or.inl hEq)
  simp [openAddDiagonal,diagonalBlockMatrix,hA i j h,hne]

theorem openForwardBlock_addDiagonal (A : BandMatrix W (n+1)) (Y : Fin (n+1) → BandMatrix W 1) (e : Fin n) :
    openForwardBlock (openAddDiagonal A Y) e=openForwardBlock A e := by
  ext i j
  have hne : e.castSucc≠e.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [openForwardBlock,extractBlock,openAddDiagonal,diagonalBlockMatrix,hne]

theorem openSuccessiveSchur_addDiagonal_eq_of_tail_eq (A : BandMatrix W (n+1))
    (i : Fin (n+1)) (Y Z : Fin (n+1) → BandMatrix W 1) (h : ∀ j, i≤j → Y j=Z j) :
    openSuccessiveSchur W n i (openAddDiagonal A Y)=openSuccessiveSchur W n i (openAddDiagonal A Z) := by
  induction n with
  | zero =>
    have hh : Y=Z := funext fun j ↦ h j (by
      change i.val≤j.val
      have hi := i.isLt
      omega)
    rw [hh]
  | succ n ih =>
    refine Fin.cases ?_ (fun j hj ↦ ?_) i h
    · intro h0
      rw [show Y=Z from funext fun k ↦ h0 k (Fin.zero_le k)]
    · rw [openSuccessiveSchur_succ,openSuccessiveSchur_succ,openTailMatrix_addDiagonal,openTailMatrix_addDiagonal]
      exact ih (openTailMatrix A) j _ _ (fun k hk ↦ hj k.succ (Fin.succ_le_succ_iff.mpr hk))

theorem openLeadingSchur_update_addDiagonal (A : BandMatrix W (n+1)) (Y : Fin (n+1) → BandMatrix W 1) :
    ∃ M : Matrix (Fin W) (Fin W) ℂ, ∀ X : BandMatrix W 1,
      openLeadingSchur (openAddDiagonal A (Function.update Y 0 X))=(M+extractBlock X 0 0)⁻¹ := by
  let T := openAddDiagonal A Y
  let B := T.submatrix (fun r : Fin W ↦ ((0 : Fin (n+1)),r)) (openTailSite (W := W))
  let C := T.submatrix (openTailSite (W := W)) (fun r : Fin W ↦ ((0 : Fin (n+1)),r))
  refine ⟨extractBlock A 0 0-B*(openTailMatrix T)⁻¹*C,?_⟩
  intro X
  let S := openAddDiagonal A (Function.update Y 0 X)
  have hB : S.submatrix (fun r : Fin W ↦ ((0 : Fin (n+1)),r)) (openTailSite (W := W))=B := by
    ext i j
    have h : (0 : Fin (n+1))≠j.1.succ := (Fin.succ_ne_zero _).symm
    simp [S,B,T,Matrix.submatrix_apply,openAddDiagonal,openTailSite,diagonalBlockMatrix,h]
  have hC : S.submatrix (openTailSite (W := W)) (fun r : Fin W ↦ ((0 : Fin (n+1)),r))=C := by
    ext i j
    have h : i.1.succ≠(0 : Fin (n+1)) := Fin.succ_ne_zero _
    simp [S,C,T,Matrix.submatrix_apply,openAddDiagonal,openTailSite,diagonalBlockMatrix,h]
  have hT : openTailMatrix S=openTailMatrix T := by
    unfold S T
    rw [openTailMatrix_addDiagonal,openTailMatrix_addDiagonal]
    congr 1
  have hD : extractBlock S 0 0=extractBlock A 0 0+extractBlock X 0 0 := by
    ext i j
    simp [S,openAddDiagonal,extractBlock,diagonalBlockMatrix]
  unfold openLeadingSchur
  change (extractBlock S 0 0-
    S.submatrix (fun r : Fin W ↦ ((0 : Fin (n+1)),r)) (openTailSite (W := W))*(openTailMatrix S)⁻¹*
    S.submatrix (openTailSite (W := W)) (fun r : Fin W ↦ ((0 : Fin (n+1)),r)))⁻¹=_
  rw [hB,hC,hT,hD]
  congr 1
  abel

/-- For any fixed exterior, the selected Schur factor is the inverse of
the selected Gaussian block plus a deterministic matrix. -/
theorem openSuccessiveSchur_update_addDiagonal (A : BandMatrix W (n+1))
    (i : Fin (n+1)) (Y : Fin (n+1) → BandMatrix W 1) :
    ∃ M : Matrix (Fin W) (Fin W) ℂ, ∀ X : BandMatrix W 1,
      openSuccessiveSchur W n i (openAddDiagonal A (Function.update Y i X))=(M+extractBlock X 0 0)⁻¹ := by
  induction n with
  | zero =>
    have hi : i=0 := Fin.ext (by have := i.isLt; simp)
    rw [hi]
    exact openLeadingSchur_update_addDiagonal A Y
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [openSuccessiveSchur_zero]
      exact openLeadingSchur_update_addDiagonal A Y
    · obtain ⟨M,hM⟩ := ih (openTailMatrix A) j (fun b ↦ Y b.succ)
      refine ⟨M,fun X ↦ ?_⟩
      rw [openSuccessiveSchur_succ,openTailMatrix_addDiagonal]
      have he : (fun b : Fin (n+1) ↦ Function.update Y j.succ X b.succ) =
          Function.update (fun b ↦ Y b.succ) j X := by
        funext b
        by_cases hb : b=j
        · subst b
          simp
        · simp [Function.update_of_ne (fun h ↦ hb (Fin.succ_injective _ h)),Function.update_of_ne hb]
      rw [he,hM]

end NHBandPoisson
