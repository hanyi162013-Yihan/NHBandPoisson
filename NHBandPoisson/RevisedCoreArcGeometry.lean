module

public import NHBandPoisson.RevisedCoreArcEvaluation
public import NHBandPoisson.RingBlockRotation

/-! The two paths used for interior and exterior propagation. -/

@[expose] public noncomputable section

open scoped Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedCoreArc

variable {L n s : ℕ}

def full (n : ℕ) : RevisedCoreArc (OpenAdjacent (ℓ:=n)) n where
  block := Function.Embedding.refl _
  bond _ _ h := h
  interior _ _ j h := ⟨j,h,rfl⟩

def periodic (s : ℕ) (hs : s+n ≤ L) : RevisedCoreArc (Adjacent (ℓ:=L)) n where
  block := boxIntervalBlockEmbedding s hs
  bond i j h := openAdjacent_adjacent ((openAdjacent_boxInterval_iff s hs i j).mpr h)
  interior := by
    intro i hi b h
    unfold revisedCoreEnd at hi
    obtain ⟨ha,hb,hb'⟩ := revisedCore_interior_adjacent hs i (by omega) (by omega) b h
    let j : Fin n := ⟨b.val-s,by omega⟩
    have he : boxIntervalBlockEmbedding s hs j = b := Fin.ext (Nat.add_sub_of_le hb)
    exact ⟨j,(openAdjacent_boxInterval_iff s hs i j).mp (he.symm ▸ ha),he⟩

def path (s : ℕ) (hs : s+n ≤ L) : RevisedCoreArc (OpenAdjacent (ℓ:=L)) n where
  block := boxIntervalBlockEmbedding s hs
  bond i j h := (openAdjacent_boxInterval_iff s hs i j).mpr h
  interior i hi b h := (periodic s hs).interior i hi b (openAdjacent_adjacent h)

def rotate [NeZero L] (A : RevisedCoreArc (Adjacent (ℓ:=L)) n) (x : Fin L) :
    RevisedCoreArc (Adjacent (ℓ:=L)) n where
  block := ⟨fun i ↦ A.block i + x,fun _ _ h ↦ A.block.injective (add_right_cancel h)⟩
  bond i j h := (adjacent_rotate_iff _ _ _).mpr (A.bond i j h)
  interior := by
    intro i hi b h
    have he : Adjacent (A.block i) (b-x) := by
      apply (adjacent_rotate_iff x _ _).mp
      rw [sub_add_cancel]
      exact h
    obtain ⟨j,hj,hj'⟩ := A.interior i hi _ he
    refine ⟨j,hj,?_⟩
    change A.block j + x = b
    rw [hj',sub_add_cancel]

def cyclic [NeZero L] (x : Fin L) (hs : n ≤ L) : RevisedCoreArc (Adjacent (ℓ:=L)) n :=
  (periodic 0 (show 0+n ≤ L by omega)).rotate x

theorem cyclic_val [NeZero L] (x : Fin L) (hs : n ≤ L) (i : Fin n) :
    ((cyclic x hs).block i).val =
      if L ≤ i.val + x.val then i.val+x.val-L else i.val+x.val := by
  change (boxIntervalBlockEmbedding 0 (show 0+n ≤ L by omega) i + x).val = _
  simp [Fin.val_add_eq_ite,boxIntervalBlockEmbedding]

theorem path_val (s : ℕ) (hs : s+n ≤ L) (i : Fin n) :
    ((path s hs).block i).val = s+i.val := rfl

theorem periodic_val (s : ℕ) (hs : s+n ≤ L) (i : Fin n) :
    ((periodic s hs).block i).val = s+i.val := rfl

end NHBandPoisson.RevisedCoreArc
