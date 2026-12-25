module

public import NHBandPoisson.OpenSingleCutLocality

/-! Scalar site coordinates for splitting an open path and composing
restrictions to nested intervals. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L M r n : ℕ}

def pathSplitLeftEmbedding (W L M : ℕ) : Site W L ↪ Site W (L+M) :=
  boxIntervalSiteEmbedding W 0 (by omega)

def pathSplitRightEmbedding (W L M : ℕ) : Site W M ↪ Site W (L+M) :=
  boxIntervalSiteEmbedding W L (le_refl _)

def pathSplitFunction {E : Type*} (F : Site W L → E) (G : Site W M → E) (x : Site W (L+M)) : E :=
  Fin.addCases (fun b ↦ F (b,x.2)) (fun b ↦ G (b,x.2)) x.1

theorem pathSplitLeftEmbedding_block_val (x : Site W L) :
    (pathSplitLeftEmbedding W L M x).1.val=x.1.val := by
  change 0+x.1.val=x.1.val
  omega

theorem pathSplitRightEmbedding_block_val (x : Site W M) :
    (pathSplitRightEmbedding W L M x).1.val=L+x.1.val := rfl

@[simp] theorem pathSplitFunction_left {E : Type*} (F : Site W L → E) (G : Site W M → E) (x : Site W L) :
    pathSplitFunction F G (pathSplitLeftEmbedding W L M x)=F x := by
  have h : (pathSplitLeftEmbedding W L M x).1=Fin.castAdd M x.1 :=
    Fin.ext (pathSplitLeftEmbedding_block_val x)
  simp only [pathSplitFunction,h,Fin.addCases_left]
  rfl

@[simp] theorem pathSplitFunction_right {E : Type*} (F : Site W L → E) (G : Site W M → E) (x : Site W M) :
    pathSplitFunction F G (pathSplitRightEmbedding W L M x)=G x := by
  have h : (pathSplitRightEmbedding W L M x).1=Fin.natAdd L x.1 := rfl
  simp only [pathSplitFunction,h,Fin.addCases_right]
  rfl

theorem exists_pathSplitEmbedding_eq (x : Site W (L+M)) :
    (∃ y, pathSplitLeftEmbedding W L M y=x) ∨ (∃ y, pathSplitRightEmbedding W L M y=x) := by
  by_cases hx : x.1.val<L
  · refine Or.inl ⟨(⟨x.1.val,hx⟩,x.2),Prod.ext ?_ rfl⟩
    apply Fin.ext
    exact pathSplitLeftEmbedding_block_val _
  · have h := x.1.isLt
    refine Or.inr ⟨(⟨x.1.val-L,by omega⟩,x.2),Prod.ext ?_ rfl⟩
    apply Fin.ext
    change L+(x.1.val-L)=x.1.val
    omega

theorem sum_pathSplitFunction {E : Type*} [AddCommMonoid E] (F : Site W L → E) (G : Site W M → E) :
    (∑ x, pathSplitFunction F G x)=(∑ x, F x)+(∑ x, G x) := by
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  simp [pathSplitFunction,Fin.addCases_right]

theorem sum_pathSplitFunction_apply {Ω E : Type*} [AddCommMonoid E]
    (F : Site W L → Ω → E) (G : Site W M → Ω → E) (x : Ω) :
    (∑ i, pathSplitFunction F G i x)=(∑ i, F i x)+(∑ j, G j x) := by
  have h := congrFun (sum_pathSplitFunction F G) x
  simpa only [Finset.sum_apply,Pi.add_apply] using h

theorem boxIntervalSiteEmbedding_trans_eq (s t : ℕ) (h₁ : s+r≤L) (h₂ : t+n≤r)
    (h₃ : s+t+n≤L) :
    (boxIntervalSiteEmbedding W t h₂).trans (boxIntervalSiteEmbedding W s h₁) =
      boxIntervalSiteEmbedding W (s+t) h₃ := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · apply Fin.ext
    change s+(t+x.1.val)=s+t+x.1.val
    omega
  · rfl

theorem measurePreserving_openIntervalRestriction (W : ℕ) (s : ℕ) (h : s+r≤L) :
    let e := boxIntervalSiteEmbedding W s h
    MeasurePreserving (fun A : BandMatrix W L ↦ A.submatrix e e) (openMatrixLaw W L) (openMatrixLaw W r) :=
  ⟨(continuous_id.matrix_submatrix _ _).measurable,openMatrixLaw_map_boxInterval W s h⟩

theorem measurable_pathSplitFunction_apply {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (F : Site W L → Ω → E) (G : Site W M → Ω → E) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (x : Site W (L+M)) : Measurable (pathSplitFunction F G x) := by
  obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
  · simpa only [pathSplitFunction_left] using hF i
  · simpa only [pathSplitFunction_right] using hG j

end NHBandPoisson
