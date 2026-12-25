module

public import NHBandPoisson.OpenGapSupport
public import NHBandPoisson.OpenSchurProduct

/-! Eliminate the internal gaps of an actual open block chain. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openGapKeptSite (g : Fin (n+1) → ℕ) (i : Site W (n+1)) : Site W (openGapCells g) :=
  (openGapKept g i.1,i.2)

def openGapInternalSite (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (i : Site W (g b)) :
    Site W (openGapCells g) :=
  (openGapInterior g b i.1,i.2)

@[simp] theorem openGapSiteEquiv_inl (g : Fin (n+1) → ℕ) (i : Site W (n+1)) :
    openGapSiteEquiv W g (.inl i)=openGapKeptSite g i := rfl

@[simp] theorem openGapSiteEquiv_inr (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Site W (g b)) :
    openGapSiteEquiv W g (.inr ⟨b,j⟩)=openGapInternalSite g b j := rfl

def openGapInternalMatrix (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g)) (b : Fin (n+1)) :
    BandMatrix W (g b) :=
  A.submatrix (openGapInternalSite g b) (openGapInternalSite g b)

def openGapEntering (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g)) (b : Fin (n+1)) :
    Matrix (Site W (n+1)) (Site W (g b)) ℂ :=
  A.submatrix (openGapKeptSite g) (openGapInternalSite g b)

def openGapLeaving (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g)) (b : Fin (n+1)) :
    Matrix (Site W (g b)) (Site W (n+1)) ℂ :=
  A.submatrix (openGapInternalSite g b) (openGapKeptSite g)

noncomputable def openGapCompressed (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g)) :
    BandMatrix W (n+1) :=
  A.submatrix (openGapKeptSite g) (openGapKeptSite g) -
    ∑ b, openGapEntering g A b*(openGapInternalMatrix g A b)⁻¹*openGapLeaving g A b

theorem openGapEliminated_eq_blockDiagonal (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hSparse : openPathSupportedMatrix A) :
    A.submatrix (openGapSiteEquiv W g ∘ Sum.inr) (openGapSiteEquiv W g ∘ Sum.inr) =
      Matrix.blockDiagonal' (openGapInternalMatrix g A) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact hSparse _ _ (openAdjacent_gapInterior_of_different g i j h a.1 b.1)

theorem openGapBlockDiagonal_det_ne_zero (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hD : ∀ b, (openGapInternalMatrix g A b).det≠0) :
    (Matrix.blockDiagonal' (openGapInternalMatrix g A)).det≠0 := by
  let T := Matrix.blockDiagonal' (openGapInternalMatrix g A)
  let S := Matrix.blockDiagonal' (fun b ↦ (openGapInternalMatrix g A b)⁻¹)
  have hRight : T*S=1 := by
    unfold T S
    rw [← Matrix.blockDiagonal'_mul]
    have h (b : Fin (n+1)) : openGapInternalMatrix g A b*(openGapInternalMatrix g A b)⁻¹=1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD b))
    simp_rw [h]
    exact Matrix.blockDiagonal'_one
  intro ht
  have h := congrArg Matrix.det hRight
  rw [Matrix.det_mul,ht,zero_mul,Matrix.det_one] at h
  exact zero_ne_one h

theorem submatrix_inv_eq_openGapCompressed (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hSparse : openPathSupportedMatrix A) (hA : A.det≠0)
    (hD : ∀ b, (openGapInternalMatrix g A b).det≠0) :
    A⁻¹.submatrix (openGapKeptSite g) (openGapKeptSite g) = (openGapCompressed g A)⁻¹ := by
  let e := openGapSiteEquiv W g
  have he := openGapEliminated_eq_blockDiagonal g A hSparse
  have hD' : (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det≠0 := by
    rw [he]
    exact openGapBlockDiagonal_det_ne_zero g A hD
  have h := submatrix_inv_eq_schur A e hA hD'
  rw [he,schurGap_correction_eq_sum _ _ _ hD] at h
  exact h

theorem openGapKept_adjacent_of_joint {i j a : Fin (n+1)}
    (hi : i=a ∨ i.val=a.val+1) (hj : j=a ∨ j.val=a.val+1) : OpenAdjacent i j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Or.inl (hi.trans hj.symm)
  · exact Or.inr (Or.inl (by rw [hi,hj]))
  · exact Or.inr (Or.inr (by rw [hj,hi]))
  · exact Or.inl (Fin.ext (hi.trans hj.symm))

theorem openGapEntering_apply_zero (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hSparse : openPathSupportedMatrix A) (b : Fin (n+1)) (i : Site W (n+1))
    (hi : ¬(i.1=b ∨ i.1.val=b.val+1)) (j : Site W (g b)) :
    openGapEntering g A b i j=0 := by
  apply hSparse
  intro h
  have h' := (openAdjacent_gapKept_interior_iff g i.1 b j.1).mp h
  exact hi (h'.imp And.left And.left)

theorem openGapLeaving_apply_zero (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hSparse : openPathSupportedMatrix A) (b : Fin (n+1)) (j : Site W (n+1))
    (hj : ¬(j.1=b ∨ j.1.val=b.val+1)) (i : Site W (g b)) :
    openGapLeaving g A b i j=0 := by
  apply hSparse
  intro h
  have h' := (openAdjacent_gapKept_interior_iff g j.1 b i.1).mp (openAdjacent_comm.mp h)
  exact hj (h'.imp And.left And.left)

/-- Eliminating disjoint gaps preserves the nearest-neighbor path
support on the retained block order. -/
theorem openPathSupportedMatrix_gapCompressed (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hSparse : openPathSupportedMatrix A) : openPathSupportedMatrix (openGapCompressed g A) := by
  intro i j hij
  unfold openGapCompressed
  rw [Matrix.sub_apply,Matrix.sum_apply]
  have hA : A.submatrix (openGapKeptSite g) (openGapKeptSite g) i j=0 := by
    apply hSparse
    intro h
    rcases (openAdjacent_gapKept_iff g i.1 j.1).mp h with h | h | h
    · exact hij (Or.inl h)
    · exact hij (Or.inr (Or.inl h.1.symm))
    · exact hij (Or.inr (Or.inr h.1.symm))
  rw [hA]
  suffices h : (∑ b, (openGapEntering g A b*(openGapInternalMatrix g A b)⁻¹*openGapLeaving g A b) i j)=0 by
    rw [h,sub_zero]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hi : i.1=b ∨ i.1.val=b.val+1
  · have hj : ¬(j.1=b ∨ j.1.val=b.val+1) :=
      fun h ↦ hij (openGapKept_adjacent_of_joint hi h)
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [openGapLeaving_apply_zero g A hSparse b j hj t,mul_zero]
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [Matrix.mul_apply]
    have h : (∑ x, openGapEntering g A b i x*(openGapInternalMatrix g A b)⁻¹ x t)=0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [openGapEntering_apply_zero g A hSparse b i hi x,zero_mul]
    rw [h,zero_mul]

end NHBandPoisson
