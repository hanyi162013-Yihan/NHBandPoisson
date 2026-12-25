module

public import NHBandPoisson.EntryMarginals
public import NHBandPoisson.OpenBox

/-! A principal interval of a Gaussian box has the independent open-chain
law on that interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ r : ℕ}

def boxIntervalBlockEmbedding (s : ℕ) (h : s+r≤ℓ) : Fin r ↪ Fin ℓ where
  toFun b := ⟨s+b.val, by have := b.isLt; omega⟩
  inj' := fun b c h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)

def boxIntervalSiteEmbedding (W : ℕ) (s : ℕ) (h : s+r≤ℓ) : Site W r ↪ Site W ℓ where
  toFun i := (boxIntervalBlockEmbedding s h i.1,i.2)
  inj' := fun _ _ h ↦ Prod.ext ((boxIntervalBlockEmbedding s _).injective (congrArg Prod.fst h))
    (congrArg (fun t : Site W ℓ ↦ t.2) h)

theorem openAdjacent_boxInterval_iff (s : ℕ) (h : s+r≤ℓ) (b c : Fin r) :
    OpenAdjacent (boxIntervalBlockEmbedding s h b) (boxIntervalBlockEmbedding s h c) ↔ OpenAdjacent b c := by
  unfold OpenAdjacent
  rw [(boxIntervalBlockEmbedding s h).injective.eq_iff]
  change (b=c ∨ s+b.val+1=s+c.val ∨ s+c.val+1=s+b.val) ↔
    (b=c ∨ b.val+1=c.val ∨ c.val+1=b.val)
  have hb : s+b.val+1=s+c.val ↔ b.val+1=c.val := by omega
  have hc : s+c.val+1=s+b.val ↔ c.val+1=b.val := by omega
  rw [hb,hc]

theorem adjacent_boxInterval_iff (s : ℕ) (h : s+r≤ℓ) (hr : r<ℓ) (b c : Fin r) :
    Adjacent (boxIntervalBlockEmbedding s h b) (boxIntervalBlockEmbedding s h c) ↔ OpenAdjacent b c := by
  unfold Adjacent OpenAdjacent
  rw [(boxIntervalBlockEmbedding s h).injective.eq_iff]
  change (b=c ∨ (s+b.val+1)%ℓ=s+c.val ∨ (s+c.val+1)%ℓ=s+b.val) ↔
    (b=c ∨ b.val+1=c.val ∨ c.val+1=b.val)
  have hMod (x y : Fin r) : (s+x.val+1)%ℓ=s+y.val ↔ x.val+1=y.val := by
    have hx := x.isLt
    have hy := y.isLt
    by_cases ht : s+x.val+1<ℓ
    · rw [Nat.mod_eq_of_lt ht]
      omega
    · have ht' : s+x.val+1=ℓ := by omega
      rw [ht',Nat.mod_self]
      omega
  rw [hMod,hMod]

def openIntervalEntryEmbedding (W : ℕ) (s : ℕ) (h : s+r≤ℓ) :
    OpenDirectedEntry W r ↪ OpenDirectedEntry W ℓ where
  toFun j := ⟨(boxIntervalSiteEmbedding W s h j.val.1,boxIntervalSiteEmbedding W s h j.val.2),
    (openAdjacent_boxInterval_iff s h _ _).mpr j.property⟩
  inj' := fun _ _ h' ↦ Subtype.ext (Prod.ext
    ((boxIntervalSiteEmbedding W s h).injective (congrArg (fun t : OpenDirectedEntry W ℓ ↦ t.val.1) h'))
    ((boxIntervalSiteEmbedding W s h).injective (congrArg (fun t : OpenDirectedEntry W ℓ ↦ t.val.2) h')))

def ringIntervalEntryEmbedding (W : ℕ) (s : ℕ) (h : s+r≤ℓ) (hr : r<ℓ) :
    OpenDirectedEntry W r ↪ DirectedEntry W ℓ where
  toFun j := ⟨(boxIntervalSiteEmbedding W s h j.val.1,boxIntervalSiteEmbedding W s h j.val.2),
    (adjacent_boxInterval_iff s h hr _ _).mpr j.property⟩
  inj' := fun _ _ h' ↦ Subtype.ext (Prod.ext
    ((boxIntervalSiteEmbedding W s h).injective (congrArg (fun t : DirectedEntry W ℓ ↦ t.val.1) h'))
    ((boxIntervalSiteEmbedding W s h).injective (congrArg (fun t : DirectedEntry W ℓ ↦ t.val.2) h')))

theorem openMatrixLaw_map_boxInterval (W : ℕ) (s : ℕ) (h : s+r≤ℓ) :
    (openMatrixLaw W ℓ).map (fun A ↦ A.submatrix (boxIntervalSiteEmbedding W s h)
      (boxIntervalSiteEmbedding W s h)) = openMatrixLaw W r := by
  let E := boxIntervalSiteEmbedding W s h
  let J := openIntervalEntryEmbedding W s h
  let T (A : BandMatrix W ℓ) := A.submatrix E E
  let F (x : OpenDirectedEntry W ℓ → ℂ) := fun j : OpenDirectedEntry W r ↦ x (J j)
  have hT : Measurable T := (continuous_id.matrix_submatrix E E).measurable
  have hF : MeasurePreserving F (openSampleLaw W ℓ) (openSampleLaw W r) :=
    measurePreserving_pi_restrict_embedding J (entryLaw W)
  have he : T ∘ assembleOpen = assembleOpen ∘ F := by
    funext x i j
    change assembleOpen x (E i) (E j)=assembleOpen (F x) i j
    by_cases hs : OpenAdjacent i.1 j.1
    · have hL : OpenAdjacent (E i).1 (E j).1 := (openAdjacent_boxInterval_iff s h i.1 j.1).mpr hs
      rw [assembleOpen,assembleOpen,dite_eq_left hL,dite_eq_left hs]
      rfl
    · have hL : ¬OpenAdjacent (E i).1 (E j).1 := fun ha ↦ hs ((openAdjacent_boxInterval_iff s h i.1 j.1).mp ha)
      rw [assembleOpen,assembleOpen,dite_eq_right hL,dite_eq_right hs]
  unfold openMatrixLaw
  change ((openSampleLaw W ℓ).map assembleOpen).map T=_
  rw [Measure.map_map hT (continuous_assembleOpen W ℓ).measurable,he,
    ← Measure.map_map (continuous_assembleOpen W r).measurable hF.measurable,hF.map_eq]

/-- A proper principal interval of a ring has the open-chain law, since
there is no wraparound edge with both endpoints in that interval. -/
theorem matrixLaw_map_boxInterval (W : ℕ) (s : ℕ) (h : s+r≤ℓ) (hr : r<ℓ) :
    (matrixLaw W ℓ).map (fun A ↦ A.submatrix (boxIntervalSiteEmbedding W s h)
      (boxIntervalSiteEmbedding W s h)) = openMatrixLaw W r := by
  let E := boxIntervalSiteEmbedding W s h
  let J := ringIntervalEntryEmbedding W s h hr
  let T (A : BandMatrix W ℓ) := A.submatrix E E
  let F (x : DirectedEntry W ℓ → ℂ) := fun j : OpenDirectedEntry W r ↦ x (J j)
  have hT : Measurable T := (continuous_id.matrix_submatrix E E).measurable
  have hF : MeasurePreserving F (sampleLaw W ℓ) (openSampleLaw W r) :=
    measurePreserving_pi_restrict_embedding J (entryLaw W)
  have he : T ∘ assemble = assembleOpen ∘ F := by
    funext x i j
    change assemble x (E i) (E j)=assembleOpen (F x) i j
    by_cases hs : OpenAdjacent i.1 j.1
    · have hL : Adjacent (E i).1 (E j).1 := (adjacent_boxInterval_iff s h hr i.1 j.1).mpr hs
      rw [assemble,assembleOpen,dite_eq_left hL,dite_eq_left hs]
      rfl
    · have hL : ¬Adjacent (E i).1 (E j).1 := fun ha ↦ hs ((adjacent_boxInterval_iff s h hr i.1 j.1).mp ha)
      rw [assemble,assembleOpen,dite_eq_right hL,dite_eq_right hs]
  unfold matrixLaw openMatrixLaw
  change ((sampleLaw W ℓ).map assemble).map T=_
  rw [Measure.map_map hT (continuous_assemble W ℓ).measurable,he,
    ← Measure.map_map (continuous_assembleOpen W r).measurable hF.measurable,hF.map_eq]

end NHBandPoisson
