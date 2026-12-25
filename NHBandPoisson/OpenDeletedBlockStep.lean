module

public import NHBandPoisson.OpenDeletedBlockGeometry

/-! The off-diagonal Green block follows the first bond into the
component containing its target after the source block is removed. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem openAdjacent_to_right_iff (a : Fin ℓ) (i : Fin (openRightLength a)) :
    OpenAdjacent a (openRightBlock a i) ↔ i.val=0 := by
  unfold OpenAdjacent
  simp only [openRightBlock_val]
  constructor
  · rintro (h|h|h)
    · have h' := congrArg Fin.val h
      simp only [openRightBlock_val] at h'
      omega
    · omega
    · omega
  · intro h
    exact Or.inr (Or.inl (by omega))

theorem openAdjacent_to_left_iff (a : Fin ℓ) (i : Fin a.val) :
    OpenAdjacent a (openLeftBlock a i) ↔ i.val+1=a.val := by
  unfold OpenAdjacent
  simp only [openLeftBlock_val]
  constructor
  · rintro (h|h|h)
    · have h' := congrArg Fin.val h
      simp only [openLeftBlock_val] at h'
      have := i.isLt
      omega
    · have := i.isLt
      omega
    · exact h
  · exact fun h ↦ Or.inr (Or.inr h)

theorem extractBlock_inv_openRight_step (A : BandMatrix W ℓ) (a : Fin ℓ) (j : Fin (openRightLength a))
    (hA : openPathSupportedMatrix A) (hM : A.det≠0) (hD : (deletedBlockMatrix A a).det≠0)
    (hR : (openRightMatrix A a).det≠0) :
    let f : Fin (openRightLength a) := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    extractBlock A⁻¹ a (openRightBlock a j) =
      -(extractBlock A⁻¹ a a*extractBlock A a (openRightBlock a f)*extractBlock (openRightMatrix A a)⁻¹ f j) := by
  intro f
  let e := openDeletedBlockIndexEquiv a
  have h := extractBlock_inv_row_eq_deletedBlockSum A a (openRightDeletedBlock a j) hM hD
  have hI := openDeletedBlockMatrix_inv_reindex A a hA hD hR
  have hRR (i : Fin (openRightLength a)) : deletedBlockExtract (deletedBlockMatrix A a)⁻¹
      (openRightDeletedBlock a i) (openRightDeletedBlock a j)=extractBlock (openRightMatrix A a)⁻¹ i j := by
    ext r s
    exact congrArg (fun B : Matrix (Site W a.val ⊕ Site W (openRightLength a))
      (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ B (.inr (i,r)) (.inr (j,s))) hI
  have hLR (i : Fin a.val) : deletedBlockExtract (deletedBlockMatrix A a)⁻¹
      (openLeftDeletedBlock a i) (openRightDeletedBlock a j)=0 := by
    ext r s
    exact congrArg (fun B : Matrix (Site W a.val ⊕ Site W (openRightLength a))
      (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ B (.inl (i,r)) (.inr (j,s))) hI
  change extractBlock A⁻¹ a (openRightBlock a j) = _ at h
  rw [h,Fintype.sum_eq_single (openRightDeletedBlock a f)]
  · rw [hRR,Matrix.mul_assoc]
    rfl
  · intro i hi
    obtain ⟨u,rfl⟩ := e.surjective i
    rcases u with u | u
    · change extractBlock A a (openLeftBlock a u)*deletedBlockExtract (deletedBlockMatrix A a)⁻¹
        (openLeftDeletedBlock a u) (openRightDeletedBlock a j) = 0
      rw [hLR,mul_zero]
    · have hu : u.val≠0 := fun h0 ↦ hi (congrArg (openRightDeletedBlock a) (Fin.ext h0))
      have hZero : extractBlock A a (openRightBlock a u)=0 := by
        ext r s
        exact hA _ _ (fun h' ↦ hu ((openAdjacent_to_right_iff a u).mp h'))
      change extractBlock A a (openRightBlock a u)*_ = 0
      rw [hZero,zero_mul]

theorem extractBlock_inv_openLeft_step (A : BandMatrix W ℓ) (a : Fin ℓ) (j : Fin a.val)
    (hA : openPathSupportedMatrix A) (hM : A.det≠0) (hD : (deletedBlockMatrix A a).det≠0)
    (hR : (openRightMatrix A a).det≠0) :
    let f : Fin a.val := ⟨a.val-1,by have := j.isLt; omega⟩
    extractBlock A⁻¹ a (openLeftBlock a j) =
      -(extractBlock A⁻¹ a a*extractBlock A a (openLeftBlock a f)*extractBlock (openLeftMatrix A a)⁻¹ f j) := by
  intro f
  let e := openDeletedBlockIndexEquiv a
  have h := extractBlock_inv_row_eq_deletedBlockSum A a (openLeftDeletedBlock a j) hM hD
  have hI := openDeletedBlockMatrix_inv_reindex A a hA hD hR
  have hLL (i : Fin a.val) : deletedBlockExtract (deletedBlockMatrix A a)⁻¹
      (openLeftDeletedBlock a i) (openLeftDeletedBlock a j)=extractBlock (openLeftMatrix A a)⁻¹ i j := by
    ext r s
    exact congrArg (fun B : Matrix (Site W a.val ⊕ Site W (openRightLength a))
      (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ B (.inl (i,r)) (.inl (j,s))) hI
  have hRL (i : Fin (openRightLength a)) : deletedBlockExtract (deletedBlockMatrix A a)⁻¹
      (openRightDeletedBlock a i) (openLeftDeletedBlock a j)=0 := by
    ext r s
    exact congrArg (fun B : Matrix (Site W a.val ⊕ Site W (openRightLength a))
      (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ B (.inr (i,r)) (.inl (j,s))) hI
  change extractBlock A⁻¹ a (openLeftBlock a j) = _ at h
  rw [h,Fintype.sum_eq_single (openLeftDeletedBlock a f)]
  · rw [hLL,Matrix.mul_assoc]
    rfl
  · intro i hi
    obtain ⟨u,rfl⟩ := e.surjective i
    rcases u with u | u
    · have hu : u.val+1≠a.val := fun h0 ↦ hi (congrArg (openLeftDeletedBlock a)
        (Fin.ext (by change u.val=a.val-1; omega)))
      have hZero : extractBlock A a (openLeftBlock a u)=0 := by
        ext r s
        exact hA _ _ (fun h' ↦ hu ((openAdjacent_to_left_iff a u).mp h'))
      change extractBlock A a (openLeftBlock a u)*_ = 0
      rw [hZero,zero_mul]
    · change extractBlock A a (openRightBlock a u)*deletedBlockExtract (deletedBlockMatrix A a)⁻¹
        (openRightDeletedBlock a u) (openLeftDeletedBlock a j) = 0
      rw [hRL,mul_zero]

end NHBandPoisson
