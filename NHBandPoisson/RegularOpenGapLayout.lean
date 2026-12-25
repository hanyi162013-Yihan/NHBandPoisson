module

public import NHBandPoisson.OpenGapSupport

/-! A chain with endpoints at a prescribed distance can be partitioned
into equal-size gaps and one terminal gap. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def regularOpenGapLengths (k q s : ℕ) (b : Fin (q+2)) : ℕ :=
  if b.val<q then k else if b.val=q then s else 0

@[simp] theorem regularOpenGapLengths_last (k q s : ℕ) :
    regularOpenGapLengths k q s (Fin.last (q+1))=0 := by simp [regularOpenGapLengths]

@[simp] theorem regularOpenGapLengths_penultimate (k q s : ℕ) :
    regularOpenGapLengths k q s (Fin.last q).castSucc=s := by simp [regularOpenGapLengths]

@[simp] theorem regularOpenGapLengths_early (k q s : ℕ) (i : Fin q) :
    regularOpenGapLengths k q s i.castSucc.castSucc=k := by
  simp [regularOpenGapLengths,i.isLt]

theorem openGapCells_regular (k q s : ℕ) :
    openGapCells (regularOpenGapLengths k q s)=q*(k+1)+(s+1)+1 := by
  unfold openGapCells
  rw [Fin.sum_univ_castSucc (fun b : Fin (q+2) ↦ regularOpenGapLengths k q s b+1)]
  simp only [regularOpenGapLengths_last,zero_add]
  rw [Fin.sum_univ_castSucc (fun b : Fin (q+1) ↦ regularOpenGapLengths k q s b.castSucc+1)]
  simp

theorem regularOpenGapLengths_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (k q s : ℕ) :
    (∏ e : Fin (q+1), f (regularOpenGapLengths k q s e.castSucc)) = (f k)^q*f s := by
  rw [Fin.prod_univ_castSucc]
  simp

theorem openGapCells_regular_distance (k d : ℕ) (hd : 0<d) :
    openGapCells (regularOpenGapLengths k ((d-1)/(k+1)) ((d-1)%(k+1)))=d+1 := by
  rw [openGapCells_regular]
  have h := Nat.div_add_mod (d-1) (k+1)
  rw [Nat.mul_comm] at h
  omega

end NHBandPoisson
