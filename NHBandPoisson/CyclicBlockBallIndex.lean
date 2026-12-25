module

public import NHBandPoisson.BoxIntervalTailGeometry

/-! A small cyclic block ball has its natural signed-offset enumeration,
and well-separated balls can be enumerated together without repetitions. -/

@[expose] public section

open Function Set
open scoped Classical Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]

def cyclicBlockBallIndex (a : Fin L) (r : ℕ) (j : Fin (2 * r + 1)) : Fin L :=
  a + (Int.cast ((j.val : ℤ) - (r : ℤ)) : Fin L)

theorem cyclicBlockBallIndex_mem (a : Fin L) (r : ℕ) (j : Fin (2 * r + 1)) :
    cyclicBlockBallIndex a r j ∈ cyclicBlockBall a r := by
  apply Finset.mem_image.mpr
  refine ⟨(j.val : ℤ) - (r : ℤ), Finset.mem_Icc.mpr ?_, rfl⟩
  have hj := j.isLt
  omega

theorem range_cyclicBlockBallIndex (a : Fin L) (r : ℕ) :
    Set.range (cyclicBlockBallIndex a r) = (cyclicBlockBall a r : Set (Fin L)) := by
  ext b
  constructor
  · rintro ⟨j, rfl⟩
    exact cyclicBlockBallIndex_mem a r j
  · intro hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hLo, hHi⟩ := Finset.mem_Icc.mp ht
    have hNN : 0 ≤ t + (r : ℤ) := by omega
    let j : Fin (2 * r + 1) := ⟨(t + (r : ℤ)).toNat, by omega⟩
    refine ⟨j, ?_⟩
    unfold cyclicBlockBallIndex
    have h : (j.val : ℤ) - (r : ℤ) = t := by
      change ((t + (r : ℤ)).toNat : ℤ) - (r : ℤ) = t
      rw [Int.toNat_of_nonneg hNN, add_sub_cancel_right]
    rw [h]

theorem injective_cyclicBlockBallIndex (a : Fin L) {r : ℕ} (hR : 2 * r + 1 ≤ L) :
    Injective (cyclicBlockBallIndex a r) := by
  intro i j h
  have hCast : (Nat.cast i.val : Fin L) = (Nat.cast j.val : Fin L) := by
    unfold cyclicBlockBallIndex at h
    simp only [Int.cast_sub, Int.cast_natCast] at h
    exact sub_left_inj.mp (add_left_cancel h)
  apply Fin.ext
  have hVal := congrArg Fin.val hCast
  rwa [Fin.val_cast_of_lt (i.isLt.trans_le hR), Fin.val_cast_of_lt (j.isLt.trans_le hR)] at hVal

theorem injective_familyCyclicBlockBallIndex {I : Type*} (a : I → Fin L) {r : ℕ}
    (hR : 2 * r + 1 ≤ L) (hSep : ∀ i j, i ≠ j → 2 * r < cyclicBlockDistance (a i) (a j)) :
    Injective (fun p : I × Fin (2 * r + 1) ↦ cyclicBlockBallIndex (a p.1) r p.2) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  change cyclicBlockBallIndex (a i) r u = cyclicBlockBallIndex (a j) r v at h
  have hEq : i = j := by
    by_contra hn
    have h₁ := mem_cyclicBlockBall.mp (cyclicBlockBallIndex_mem (a i) r u)
    have h₂ := mem_cyclicBlockBall.mp (cyclicBlockBallIndex_mem (a j) r v)
    have hTri := cyclicBlockDistance_triangle (a i) (cyclicBlockBallIndex (a i) r u) (a j)
    have h₂' : cyclicBlockDistance (cyclicBlockBallIndex (a i) r u) (a j) ≤ r := by
      rw [h, cyclicBlockDistance_comm]
      exact h₂
    exact (hSep i j hn).not_ge (hTri.trans (by omega))
  subst j
  exact Prod.ext rfl (injective_cyclicBlockBallIndex (a i) hR h)

end NHBandPoisson
