module

public import NHBandPoisson.EntrySplitEmbedding
public import NHBandPoisson.OpenGapKeptDiagonal
public import NHBandPoisson.OpenDiagonalSchurMoment

/-! Separate the retained diagonal entries from all entries used by the
eliminated gaps and forward bonds. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def openGapKeptEntryEmbedding (W : ℕ) (g : Fin (n+1) → ℕ) :
    GaussianDiagonalEntry W (n+1) ↪ OpenDirectedEntry W (openGapCells g) where
  toFun z := ⟨((openGapKept g z.1,z.2.val.1.2),(openGapKept g z.1,z.2.val.2.2)),Or.inl rfl⟩
  inj' := by
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    have hSite := congrArg (fun x : OpenDirectedEntry W (openGapCells g) ↦ x.val) h
    have hb : b=c := (openGapKept_injective g) (congrArg (fun x ↦ x.1.1) hSite)
    subst c
    congr 1
    apply Subtype.ext
    exact Prod.ext
      (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x ↦ x.1.2) hSite))
      (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x ↦ x.2.2) hSite))

abbrev OpenGapExteriorEntry (W : ℕ) (g : Fin (n+1) → ℕ) :=
  EntryEmbeddingExterior (openGapKeptEntryEmbedding W g)

theorem openGapKeptEntry_mem_range_iff (g : Fin (n+1) → ℕ) (j : OpenDirectedEntry W (openGapCells g)) :
    j∈Set.range (openGapKeptEntryEmbedding W g) ↔
      ∃ b, j.val.1.1=openGapKept g b ∧ j.val.2.1=openGapKept g b := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.1,rfl,rfl⟩
  · rintro ⟨b,h₁,h₂⟩
    refine ⟨⟨b,⟨((0,j.val.1.2),(0,j.val.2.2)),trivial⟩⟩,Subtype.ext ?_⟩
    exact Prod.ext (Prod.ext h₁.symm rfl) (Prod.ext h₂.symm rfl)

noncomputable def openGapExteriorMatrix (g : Fin (n+1) → ℕ) (x : OpenGapExteriorEntry W g → ℂ) :
    BandMatrix W (openGapCells g) := by
  classical
  exact fun i j ↦ if h : OpenAdjacent i.1 j.1 then
    if k : ⟨(i,j),h⟩ ∉ Set.range (openGapKeptEntryEmbedding W g) then x ⟨⟨(i,j),h⟩,k⟩ else 0
  else 0

theorem continuous_openGapExteriorMatrix (W : ℕ) (g : Fin (n+1) → ℕ) :
    Continuous (openGapExteriorMatrix (W := W) g) := by
  classical
  apply continuous_matrix
  intro i j
  by_cases h : OpenAdjacent i.1 j.1
  · by_cases k : (⟨(i,j),h⟩ : OpenDirectedEntry W (openGapCells g)) ∉
        Set.range (openGapKeptEntryEmbedding W g)
    · simpa only [openGapExteriorMatrix,dite_eq_left h,dite_eq_left k] using
        (continuous_apply (⟨⟨(i,j),h⟩,k⟩ : OpenGapExteriorEntry W g))
    · simpa only [openGapExteriorMatrix,dite_eq_left h,dite_eq_right k] using
        (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : OpenGapExteriorEntry W g → ℂ ↦ (0 : ℂ)))
  · simpa only [openGapExteriorMatrix,dite_eq_right h] using
      (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : OpenGapExteriorEntry W g → ℂ ↦ (0 : ℂ)))

theorem openPathSupportedMatrix_openGapExterior (g : Fin (n+1) → ℕ)
    (x : OpenGapExteriorEntry W g → ℂ) : openPathSupportedMatrix (openGapExteriorMatrix g x) := by
  intro i j hij
  simp only [openGapExteriorMatrix,dite_eq_right hij]

theorem assembleOpen_entrySplitKept_symm (g : Fin (n+1) → ℕ)
    (d : GaussianDiagonalEntry W (n+1) → ℂ) (x : OpenGapExteriorEntry W g → ℂ) :
    assembleOpen ((entrySplitEmbedding (openGapKeptEntryEmbedding W g)).symm (d,x)) =
      openGapExteriorMatrix g x+liftOpenGapKeptDiagonal g (assembleGaussianDiagonal d) := by
  classical
  let E := openGapKeptEntryEmbedding W g
  let e := openGapBlockEquiv g
  ext i j
  by_cases h : OpenAdjacent i.1 j.1
  · let t : OpenDirectedEntry W (openGapCells g) := ⟨(i,j),h⟩
    by_cases ht : t∈Set.range E
    · obtain ⟨a,ha⟩ := ht
      have hI : i.1=openGapKept g a.1 := (congrArg (fun q ↦ q.val.1.1) ha).symm
      have hJ : j.1=openGapKept g a.1 := (congrArg (fun q ↦ q.val.2.1) ha).symm
      have hB : i.1=j.1 := hI.trans hJ.symm
      have hTag : e.symm i.1=Sum.inl a.1 := hI ▸ e.symm_apply_apply _
      have hA : a=⟨a.1,⟨((0,i.2),(0,j.2)),trivial⟩⟩ := by
        rcases a with ⟨b,u⟩
        congr 1
        apply Subtype.ext
        exact Prod.ext
          (Prod.ext (Subsingleton.elim _ _) (congrArg (fun q ↦ q.val.1.2) ha))
          (Prod.ext (Subsingleton.elim _ _) (congrArg (fun q ↦ q.val.2.2) ha))
      simp only [assembleOpen,dite_eq_left h,Matrix.add_apply,openGapExteriorMatrix]
      rw [dite_eq_right (show (¬ (⟨(i,j),h⟩ : OpenDirectedEntry W (openGapCells g)) ∉ Set.range (openGapKeptEntryEmbedding W g)) from
        not_not_intro ⟨a,ha⟩),zero_add]
      simp only [
        liftOpenGapKeptDiagonal,diagonalBlockMatrix,Matrix.of_apply,ite_eq_left hB]
      change (entrySplitEmbedding E).symm (d,x) t =
        Sum.elim (fun b ↦ extractBlock (assembleGaussianDiagonal d b) 0 0) (fun _ ↦ 0) (e.symm i.1) i.2 j.2
      rw [← ha,entrySplitEmbedding_symm_apply_inside,hTag]
      exact congrArg d hA
    · have hL : liftOpenGapKeptDiagonal g (assembleGaussianDiagonal d) i j=0 := by
        unfold liftOpenGapKeptDiagonal diagonalBlockMatrix
        simp only [Matrix.of_apply]
        by_cases hB : i.1=j.1
        · rw [ite_eq_left hB]
          change Sum.elim (fun b ↦ extractBlock (assembleGaussianDiagonal d b) 0 0)
            (fun _ ↦ (0 : Matrix (Fin W) (Fin W) ℂ)) (e.symm i.1) i.2 j.2=0
          cases hTag : e.symm i.1 with
          | inl b =>
            exfalso
            have hb : openGapKept g b=i.1 :=
              (congrArg e hTag).symm.trans (e.apply_symm_apply _)
            exact ht ((openGapKeptEntry_mem_range_iff g t).mpr ⟨b,hb.symm,hB.symm.trans hb.symm⟩)
          | inr a => rfl
        · rw [ite_eq_right hB]
      simp only [assembleOpen,dite_eq_left h,Matrix.add_apply,openGapExteriorMatrix,hL,add_zero]
      rw [dite_eq_left (show (⟨(i,j),h⟩ : OpenDirectedEntry W (openGapCells g)) ∉
        Set.range (openGapKeptEntryEmbedding W g) from ht)]
      exact entrySplitEmbedding_symm_apply_outside E d x ⟨t,ht⟩
  · have hB : i.1≠j.1 := fun he ↦ h (Or.inl he)
    simp [assembleOpen,h,openGapExteriorMatrix,liftOpenGapKeptDiagonal,diagonalBlockMatrix,hB]

end NHBandPoisson
