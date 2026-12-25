module

public import NHBandPoisson.RevisedCoreEvaluatorMean
public import NHBandPoisson.PinnedIntervalCandidateIdentity
public import NHBandPoisson.EntryMarginals

/-! Site embeddings for the two endpoints and their two-block windows. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {W n : ℕ}

def revisedCoreEndBlock (hn : 2 ≤ n) (b : Fin 2) : Fin n :=
  ⟨if b = 0 then 0 else n-1,by split <;> omega⟩

theorem revisedCoreEndBlock_end (hn : 2 ≤ n) (b : Fin 2) :
    revisedCoreEnd (revisedCoreEndBlock hn b) := by
  unfold revisedCoreEnd revisedCoreEndBlock
  simp only
  split <;> omega

def revisedCoreEnds (W : ℕ) (hn : 2 ≤ n) : Site W 2 ↪ Site W n where
  toFun i := (revisedCoreEndBlock hn i.1,i.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    simp only [Prod.mk.injEq,revisedCoreEndBlock,Fin.mk.injEq] at h
    exact Prod.ext (by simp only; split_ifs at h <;> omega) h.2

theorem revisedCoreEnds_range (hn : 2 ≤ n) (i : Site W n) :
    i ∈ range (revisedCoreEnds W hn) ↔ revisedCoreEnd i.1 := by
  constructor
  · rintro ⟨k,rfl⟩
    exact revisedCoreEndBlock_end hn k.1
  · intro h
    rcases h with h | h
    · exact ⟨(0,i.2), Prod.ext (Fin.ext h.symm) rfl⟩
    · refine ⟨(1,i.2),Prod.ext (Fin.ext ?_) rfl⟩
      change n-1 = i.1.val
      omega

/-- The outer block has coordinate 0 at either end. -/
def revisedCorePair (W : ℕ) (hn : 2 ≤ n) (b : Fin 2) : Site W 2 ↪ Site W n where
  toFun j := (⟨if b = 0 then j.1.val else n-1-j.1.val,by split <;> omega⟩,j.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    simp only [Prod.mk.injEq,Fin.mk.injEq] at h
    exact Prod.ext (by simp only; split at h <;> omega) h.2

theorem revisedCorePair_range (hn : 2 ≤ n) (b : Fin 2) (j : Site W n) :
    j ∈ range (revisedCorePair W hn b) ↔ OpenAdjacent (revisedCoreEndBlock hn b) j.1 := by
  constructor
  · rintro ⟨k,rfl⟩
    simp only [OpenAdjacent,revisedCoreEndBlock,revisedCorePair,Function.Embedding.coeFn_mk,Fin.ext_iff]
    split <;> omega
  · intro h
    simp only [OpenAdjacent,revisedCoreEndBlock,Fin.ext_iff] at h
    by_cases hb : b = 0
    · simp only [hb,ite_true] at h
      exact ⟨(⟨j.1.val,by omega⟩,j.2),by subst b; rfl⟩
    · simp only [ite_eq_right (show b.val ≠ (0 : Fin 2).val from fun he ↦ hb (Fin.ext he))] at h
      refine ⟨(⟨n-1-j.1.val,by omega⟩,j.2),Prod.ext (Fin.ext ?_) rfl⟩
      simp only [revisedCorePair,Function.Embedding.coeFn_mk,ite_eq_right hb]
      omega

theorem revisedCorePair_adjacent (hn : 2 ≤ n) (i j : Site W 2) :
    OpenAdjacent (revisedCoreEnds W hn i).1 (revisedCorePair W hn i.1 j).1 :=
  (revisedCorePair_range hn i.1 _).mp ⟨j,rfl⟩

def revisedCoreEndEntry (W : ℕ) (hn : 2 ≤ n) :
    (Site W 2 × Site W 2) ↪ OpenDirectedEntry W n where
  toFun p := ⟨(revisedCoreEnds W hn p.1,revisedCorePair W hn p.1.1 p.2),
    revisedCorePair_adjacent hn _ _⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [Subtype.mk.injEq,Prod.mk.injEq] at h
    obtain rfl := (revisedCoreEnds W hn).injective h.1
    exact Prod.ext rfl ((revisedCorePair W hn _).injective h.2)

theorem revisedCoreEndEntry_off (hn : 2 ≤ n) (i : OpenDirectedEntry W n)
    (hi : ¬ revisedCoreEnd i.val.1.1) : i ∉ range (revisedCoreEndEntry W hn) := by
  rintro ⟨p,rfl⟩
  exact hi (revisedCoreEndBlock_end hn p.1.1)

end NHBandPoisson
