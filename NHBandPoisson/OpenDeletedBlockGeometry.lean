module

public import NHBandPoisson.DeletedBlockSchur

/-! Removing a block of an ordinary open chain leaves its left and
right principal intervals. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def openRightLength (a : Fin ℓ) : ℕ := ℓ-(a.val+1)

theorem openRightBound (a : Fin ℓ) : a.val+1+openRightLength a≤ℓ := by
  have := a.isLt
  unfold openRightLength
  omega

def openLeftBlock (a : Fin ℓ) : Fin a.val ↪ Fin ℓ :=
  boxIntervalBlockEmbedding 0 (by have := a.isLt; omega)

def openRightBlock (a : Fin ℓ) : Fin (openRightLength a) ↪ Fin ℓ :=
  boxIntervalBlockEmbedding (a.val+1) (openRightBound a)

@[simp] theorem openLeftBlock_val (a : Fin ℓ) (i : Fin a.val) :
    (openLeftBlock a i).val=i.val := Nat.zero_add i.val

@[simp] theorem openRightBlock_val (a : Fin ℓ) (i : Fin (openRightLength a)) :
    (openRightBlock a i).val=a.val+1+i.val := rfl

def openLeftSite (W : ℕ) (a : Fin ℓ) : Site W a.val ↪ Site W ℓ :=
  boxIntervalSiteEmbedding W 0 (by have := a.isLt; omega)

def openRightSite (W : ℕ) (a : Fin ℓ) : Site W (openRightLength a) ↪ Site W ℓ :=
  boxIntervalSiteEmbedding W (a.val+1) (openRightBound a)

def openLeftDeletedBlock (a : Fin ℓ) (i : Fin a.val) : DeletedBlock a :=
  ⟨openLeftBlock a i,fun h ↦ by have h' := congrArg Fin.val h; simp only [openLeftBlock_val] at h'; omega⟩

def openRightDeletedBlock (a : Fin ℓ) (i : Fin (openRightLength a)) : DeletedBlock a :=
  ⟨openRightBlock a i,fun h ↦ by have h' := congrArg Fin.val h; simp only [openRightBlock_val] at h'; omega⟩

def openDeletedBlockIndexInverse (a : Fin ℓ) (b : DeletedBlock a) : Fin a.val ⊕ Fin (openRightLength a) :=
  if h : b.val.val<a.val then Sum.inl ⟨b.val.val,h⟩ else
    Sum.inr ⟨b.val.val-(a.val+1),by
      have hb := b.val.isLt
      have hn : b.val.val≠a.val := fun he ↦ b.property (Fin.ext he)
      unfold openRightLength
      omega⟩

def openDeletedBlockIndexEquiv (a : Fin ℓ) : Fin a.val ⊕ Fin (openRightLength a) ≃ DeletedBlock a where
  toFun := Sum.elim (openLeftDeletedBlock a) (openRightDeletedBlock a)
  invFun := openDeletedBlockIndexInverse a
  left_inv i := by
    rcases i with i | i
    · change openDeletedBlockIndexInverse a (openLeftDeletedBlock a i)=Sum.inl i
      have h : (openLeftDeletedBlock a i).val.val<a.val := by
        change (openLeftBlock a i).val<a.val
        rw [openLeftBlock_val]
        exact i.isLt
      unfold openDeletedBlockIndexInverse
      rw [dite_eq_left h]
      exact congrArg Sum.inl (Fin.ext (openLeftBlock_val a i))
    · change openDeletedBlockIndexInverse a (openRightDeletedBlock a i)=Sum.inr i
      have h : ¬(openRightDeletedBlock a i).val.val<a.val := by
        change ¬(openRightBlock a i).val<a.val
        rw [openRightBlock_val]
        omega
      unfold openDeletedBlockIndexInverse
      rw [dite_eq_right h]
      apply congrArg Sum.inr
      apply Fin.ext
      change (openRightBlock a i).val-(a.val+1)=i.val
      rw [openRightBlock_val]
      omega
  right_inv b := by
    have hn : b.val.val≠a.val := fun he ↦ b.property (Fin.ext he)
    unfold openDeletedBlockIndexInverse
    by_cases h : b.val.val<a.val
    · simp only [dite_eq_left h,Sum.elim_inl]
      apply Subtype.ext
      exact Fin.ext (openLeftBlock_val a _)
    · simp only [dite_eq_right h,Sum.elim_inr]
      apply Subtype.ext
      apply Fin.ext
      change (openRightBlock a _).val=b.val.val
      rw [openRightBlock_val]
      change a.val+1+(b.val.val-(a.val+1))=b.val.val
      omega

def openDeletedBlockSiteEquiv (W : ℕ) (a : Fin ℓ) :
    Site W a.val ⊕ Site W (openRightLength a) ≃ DeletedBlockSite W a :=
  (Equiv.sumProdDistrib (Fin a.val) (Fin (openRightLength a)) (Fin W)).symm.trans
    ((openDeletedBlockIndexEquiv a).prodCongr (Equiv.refl _))

@[simp] theorem openDeletedBlockSiteEquiv_inl (W : ℕ) (a : Fin ℓ) (i : Site W a.val) :
    openDeletedBlockSiteEquiv W a (.inl i)=(openLeftDeletedBlock a i.1,i.2) := rfl

@[simp] theorem openDeletedBlockSiteEquiv_inr (W : ℕ) (a : Fin ℓ) (i : Site W (openRightLength a)) :
    openDeletedBlockSiteEquiv W a (.inr i)=(openRightDeletedBlock a i.1,i.2) := rfl

def openLeftMatrix (A : BandMatrix W ℓ) (a : Fin ℓ) : BandMatrix W a.val :=
  A.submatrix (openLeftSite W a) (openLeftSite W a)

def openRightMatrix (A : BandMatrix W ℓ) (a : Fin ℓ) : BandMatrix W (openRightLength a) :=
  A.submatrix (openRightSite W a) (openRightSite W a)

theorem openAdjacent_left_right_false (a : Fin ℓ) (i : Fin a.val) (j : Fin (openRightLength a)) :
    ¬OpenAdjacent (openLeftBlock a i) (openRightBlock a j) := by
  rintro (h|h|h)
  · have h' := congrArg Fin.val h
    simp only [openLeftBlock_val,openRightBlock_val] at h'
    have := i.isLt
    omega
  · simp only [openLeftBlock_val,openRightBlock_val] at h
    have := i.isLt
    omega
  · simp only [openLeftBlock_val,openRightBlock_val] at h
    have := i.isLt
    omega

theorem openDeletedBlockMatrix_reindex (A : BandMatrix W ℓ) (a : Fin ℓ) (hA : openPathSupportedMatrix A) :
    (deletedBlockMatrix A a).submatrix (openDeletedBlockSiteEquiv W a) (openDeletedBlockSiteEquiv W a) =
      Matrix.fromBlocks (openLeftMatrix A a) 0 0 (openRightMatrix A a) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · exact hA _ _ (openAdjacent_left_right_false a i.1 j.1)
  · exact hA _ _ (fun h ↦ openAdjacent_left_right_false a j.1 i.1 (openAdjacent_comm.mp h))
  · rfl

theorem openDeletedBlockMatrix_inv_reindex (A : BandMatrix W ℓ) (a : Fin ℓ)
    (hA : openPathSupportedMatrix A) (hD : (deletedBlockMatrix A a).det≠0)
    (hR : (openRightMatrix A a).det≠0) :
    (deletedBlockMatrix A a)⁻¹.submatrix (openDeletedBlockSiteEquiv W a) (openDeletedBlockSiteEquiv W a) =
      Matrix.fromBlocks (openLeftMatrix A a)⁻¹ 0 0 (openRightMatrix A a)⁻¹ := by
  let e := openDeletedBlockSiteEquiv W a
  have h := openDeletedBlockMatrix_reindex A a hA
  have hFull : (Matrix.fromBlocks (openLeftMatrix A a) 0 0 (openRightMatrix A a)).det≠0 := by
    rw [← h,Matrix.det_submatrix_equiv_self]
    exact hD
  rw [← Matrix.inv_submatrix_equiv, h,inv_fromBlocks₂₂_eq _ _ _ _ hR hFull]
  simp

end NHBandPoisson
