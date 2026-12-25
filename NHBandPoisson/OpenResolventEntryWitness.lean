module

public import NHBandPoisson.LeastSingularTail

/-! Every entry of an open-chain resolvent is nonzero for at least one
matrix of the prescribed support. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ L : ℕ}

def upperChainStep (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j ↦ if i.val+1=j.val then 1 else 0

def upperChainGreen (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j ↦ if i.val≤j.val then 1 else 0

theorem upperChainStep_mul_apply (M : Matrix (Fin L) (Fin L) ℂ) (i j : Fin L) :
    (upperChainStep L*M) i j=if h : i.val+1<L then M ⟨i.val+1,h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i.val+1<L
  · rw [dite_eq_left h]
    let k : Fin L := ⟨i.val+1,h⟩
    rw [Finset.sum_eq_single k]
    · change (if i.val+1=k.val then (1:ℂ) else 0)*M k j=M k j
      rw [ite_eq_left (show i.val+1=k.val from rfl),one_mul]
    · intro b _ hb
      have hn : i.val+1≠b.val := fun he ↦ hb (Fin.ext he.symm)
      simp [upperChainStep,hn]
    · intro hN
      exact (hN (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have hn : i.val+1≠b.val := fun he ↦ h (he ▸ b.isLt)
    simp [upperChainStep,hn]

theorem upperChainInverse (L : ℕ) : ((1 : Matrix (Fin L) (Fin L) ℂ)-upperChainStep L)⁻¹=upperChainGreen L := by
  apply Matrix.inv_eq_right_inv
  rw [sub_mul,one_mul]
  ext i j
  rw [Matrix.sub_apply,upperChainStep_mul_apply,Matrix.one_apply]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i.val+1<L
    · rw [dite_eq_left hi]
      have hN : ¬ (i.val + 1 ≤ i.val) := by omega
      simp [upperChainGreen,hN]
    · rw [dite_eq_right hi]
      simp [upperChainGreen]
  · rw [ite_eq_right he]
    by_cases hlt : i.val<j.val
    · have hi : i.val+1<L := by have := j.isLt; omega
      have h₁ : i.val≤j.val := hlt.le
      have h₂ : i.val+1≤j.val := by omega
      rw [dite_eq_left hi]
      simp only [upperChainGreen,ite_eq_left h₁,ite_eq_left h₂,sub_self]
    · have hne : i.val≠j.val := fun h ↦ he (Fin.ext h)
      have h₁ : ¬ (i.val ≤ j.val) := by omega
      have h₂ : ¬ (i.val + 1 ≤ j.val) := by omega
      by_cases hi : i.val+1<L
      · rw [dite_eq_left hi]
        simp only [upperChainGreen,ite_eq_right h₁,ite_eq_right h₂,sub_self]
      · rw [dite_eq_right hi]
        simp [upperChainGreen,h₁]

theorem openAdjacent_of_scalar_successor (hW : 0<W) (i j : Site W ℓ)
    (h : (finProdFinEquiv i).val+1=(finProdFinEquiv j).val) : OpenAdjacent i.1 j.1 := by
  have hi := i.2.isLt
  have hj := j.2.isLt
  change i.2.val+W*i.1.val+1=j.2.val+W*j.1.val at h
  have hUp (a : Site W ℓ) : a.2.val+W*a.1.val+1≤W*(a.1.val+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := a.2.isLt
    omega
  have hOrder : i.1.val≤j.1.val := by
    by_contra! hlt
    have he := Nat.mul_le_mul_left W (show j.1.val + 1 ≤ i.1.val by omega)
    have hh := hUp j
    omega
  have hNext : j.1.val ≤ i.1.val + 1 := by
    by_contra! hlt
    have he := Nat.mul_lt_mul_of_pos_left hlt hW
    have hh := hUp i
    omega
  rcases eq_or_lt_of_le hOrder with he | he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Or.inl (by omega))

def openUpperChainShift (W ℓ : ℕ) : BandMatrix W ℓ :=
  ((1 : Matrix (Fin (ℓ*W)) (Fin (ℓ*W)) ℂ)-upperChainStep (ℓ*W)).submatrix
    finProdFinEquiv finProdFinEquiv

theorem openUpperChainShift_supported (hW : 0<W) : openPathSupportedMatrix (openUpperChainShift W ℓ) := by
  intro i j hij
  have h : i≠j := fun he ↦ hij (Or.inl (congrArg Prod.fst he))
  have hn : (finProdFinEquiv i).val+1≠(finProdFinEquiv j).val :=
    fun he ↦ hij (openAdjacent_of_scalar_successor hW i j he)
  simp only [openUpperChainShift,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,
    finProdFinEquiv.injective.eq_iff,h,upperChainStep,ite_false,ite_eq_right hn,sub_zero]

theorem openUpperChainShift_inv_apply (i j : Site W ℓ) :
    (openUpperChainShift W ℓ)⁻¹ i j=if (finProdFinEquiv i).val≤(finProdFinEquiv j).val then 1 else 0 := by
  unfold openUpperChainShift
  rw [Matrix.inv_submatrix_equiv,upperChainInverse]
  rfl

theorem openUpperChainShift_det_ne_zero (W ℓ : ℕ) : (openUpperChainShift W ℓ).det≠0 := by
  intro h
  cases isEmpty_or_nonempty (Site W ℓ) with
  | inl hEmpty =>
    rw [Matrix.det_isEmpty] at h
    exact one_ne_zero h
  | inr hNE =>
    let i : Site W ℓ := Classical.choice hNE
    have hInv := Matrix.nonsing_inv_apply_not_isUnit (openUpperChainShift W ℓ) (by simp [h])
    have hI := congrArg (fun A : BandMatrix W ℓ ↦ A i i) hInv
    rw [openUpperChainShift_inv_apply] at hI
    simp at hI

theorem exists_openResolventEntry_nonzero (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    ∃ x : OpenDirectedEntry W ℓ → ℂ, (shiftedBandMatrix (assembleOpen x) z).det≠0 ∧
      (shiftedBandMatrix (assembleOpen x) z)⁻¹ i j≠0 := by
  let B := openUpperChainShift W ℓ
  let T : BandMatrix W ℓ := if (finProdFinEquiv i).val≤(finProdFinEquiv j).val then B else Bᵀ
  have hT : openPathSupportedMatrix T := by
    intro u v h
    unfold T
    split
    · exact openUpperChainShift_supported hW u v h
    · exact openUpperChainShift_supported hW v u (fun h' ↦ h (openAdjacent_comm.mp h'))
  have hDet : T.det≠0 := by
    unfold T
    split
    · exact openUpperChainShift_det_ne_zero W ℓ
    · rw [Matrix.det_transpose]
      exact openUpperChainShift_det_ne_zero W ℓ
  have hTinv : T⁻¹ i j=1 := by
    unfold T
    split
    · rename_i h
      rw [openUpperChainShift_inv_apply,ite_eq_left h]
    · rename_i h
      rw [← Matrix.transpose_nonsing_inv,Matrix.transpose_apply,openUpperChainShift_inv_apply,
        ite_eq_left (le_of_lt (lt_of_not_ge h))]
  let x (v : OpenDirectedEntry W ℓ) := (T+z • 1) v.val.1 v.val.2
  have hX : assembleOpen x=T+z • 1 := by
    ext u v
    by_cases h : OpenAdjacent u.1 v.1
    · simp only [assembleOpen,dite_eq_left h,x]
    · have hn : u≠v := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      simp [assembleOpen,h,hn,hT u v h]
  have hx : shiftedBandMatrix (assembleOpen x) z=T := by
    rw [hX,shiftedBandMatrix,add_sub_cancel_right]
  exact ⟨x,by rw [hx]; exact hDet,by rw [hx,hTinv]; exact one_ne_zero⟩

end NHBandPoisson
