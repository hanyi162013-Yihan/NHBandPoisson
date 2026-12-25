module

public import NHBandPoisson.PaddedPathCoreGeometry

/-! Embed every block into the short interval for its own core, and
verify the two padding distances for its interior blocks. -/

@[expose] public section

namespace NHBandPoisson

variable {L M : ℕ}

theorem paddedPathCoreIndex_contains (hM : 0<M) (b : Fin L) :
    paddedPathCoreStart M (paddedPathCoreIndex M b).val≤b.val ∧
      b.val < paddedPathCoreStop L M (paddedPathCoreIndex M b).val := by
  let j := b.val/M
  have hFloor : j*M≤b.val := Nat.div_mul_le_self b.val M
  have hNext : b.val < (j+1)*M := by
    have hm := Nat.mod_lt b.val hM
    have h : j*M+b.val%M=b.val := by simpa only [j,mul_comm (b.val/M) M] using Nat.div_add_mod b.val M
    rw [Nat.add_mul,one_mul]
    omega
  change j*M-M≤b.val ∧ b.val < min L ((j+2)*M)
  exact ⟨(Nat.sub_le _ _).trans hFloor,
    lt_min b.isLt (hNext.trans_le (Nat.mul_le_mul_right _ (by omega)))⟩

def paddedPathCoreLocalIndex (hM : 0<M) (b : Fin L) :
    Fin (paddedPathCoreLength L M (paddedPathCoreIndex M b).val) :=
  ⟨b.val-paddedPathCoreStart M (paddedPathCoreIndex M b).val,by
    obtain ⟨hLeft,hRight⟩ := paddedPathCoreIndex_contains hM b
    unfold paddedPathCoreLength
    omega⟩

theorem paddedPathCoreLocalIndex_add (hM : 0<M) (b : Fin L) :
    paddedPathCoreStart M (paddedPathCoreIndex M b).val+(paddedPathCoreLocalIndex hM b).val=b.val := by
  exact Nat.add_sub_of_le (paddedPathCoreIndex_contains hM b).1

theorem paddedPathCoreLocalIndex_depth (hM : 0<M) (b : Fin L)
    (hL : M≤b.val) (hR : b.val+M < L) :
    M≤blockDistanceToIntervalEnds (paddedPathCoreLocalIndex hM b) := by
  obtain ⟨hl,hr⟩ := paddedPathCoreIndex_padding hM b hL hR
  unfold blockDistanceToIntervalEnds paddedPathCoreLocalIndex paddedPathCoreLength
  simp only
  omega

def paddedPathCorePlacement (hM : 0<M) (b : Fin L) :
    Σ j : Fin (paddedPathCoreCount L M), Fin (paddedPathCoreLength L M j.val) :=
  ⟨paddedPathCoreIndex M b,paddedPathCoreLocalIndex hM b⟩

theorem paddedPathCorePlacement_injective (hM : 0<M) :
    Function.Injective (paddedPathCorePlacement (L := L) hM) := by
  intro b₁ b₂ h
  apply Fin.ext
  have h' := congrArg (fun p : Σ j : Fin (paddedPathCoreCount L M),
      Fin (paddedPathCoreLength L M j.val) ↦ paddedPathCoreStart M p.1.val+p.2.val) h
  exact (paddedPathCoreLocalIndex_add hM b₁).symm.trans (h'.trans (paddedPathCoreLocalIndex_add hM b₂))

end NHBandPoisson
