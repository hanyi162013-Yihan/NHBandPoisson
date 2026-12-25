module

public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! Closed unitary increments and one starting value determine the ring
heights by ordered prefixes. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def ginibreClosedHeightReadout {G : Type*} [Group G] {n : ℕ}
    (a : G) (x : Fin (n+1) → G) (j : Fin (n+1)) : G :=
  a*ginibreOrderedFinProduct (x ∘ Fin.castLE j.isLt.le)

private theorem ginibreOrderedFinProduct_prefix_succ {G : Type*} [Group G] {L m : ℕ}
    (hm : m<L) (x : Fin L → G) :
    ginibreOrderedFinProduct (x ∘ Fin.castLE (show m+1≤L by omega))=
      ginibreOrderedFinProduct (x ∘ Fin.castLE (show m≤L by omega))*x ⟨m,hm⟩ := by
  have he : (x ∘ Fin.castLE (show m+1≤L by omega))=
      Fin.snoc (x ∘ Fin.castLE (show m≤L by omega)) (x ⟨m,hm⟩) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,Function.comp_apply]; rfl
    | cast j => simp only [Fin.snoc_castSucc,Function.comp_apply]; rfl
  rw [he,ginibreOrderedFinProduct_snoc]

@[simp] theorem ginibreClosedHeightReadout_zero {G : Type*} [Group G] {n : ℕ}
    (a : G) (x : Fin (n+1) → G) :
    ginibreClosedHeightReadout a x 0=a := by
  unfold ginibreClosedHeightReadout
  change a*ginibreOrderedFinProduct (n:=0) _=a
  simp

set_option maxHeartbeats 1800000 in
theorem ginibreClosedHeightReadout_rotate {G : Type*} [Group G] {n : ℕ}
    (a : G) (x : Fin (n+1) → G) (h : ginibreOrderedFinProduct x=1) (i : Fin (n+1)) :
    ginibreClosedHeightReadout a x (finRotate (n+1) i)=ginibreClosedHeightReadout a x i*x i := by
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last,ginibreClosedHeightReadout_zero]
    unfold ginibreClosedHeightReadout
    rw [mul_assoc]
    have he := ginibreOrderedFinProduct_prefix_succ (show n<n+1 by omega) x
    change ginibreOrderedFinProduct x=
      ginibreOrderedFinProduct (x ∘ Fin.castLE (show n≤n+1 by omega))*x (Fin.last n) at he
    rw [← he,h,mul_one]
  | cast i =>
    have hrot : finRotate (n+1) i.castSucc=i.succ := by
      apply Fin.ext
      have hL : 1<n+1 := by have := i.isLt; omega
      rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hL]
      change (i.val+1)%(n+1)=i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    rw [hrot]
    unfold ginibreClosedHeightReadout
    change a*ginibreOrderedFinProduct (x ∘ Fin.castLE (show i.val+1≤n+1 by omega))=
      (a*ginibreOrderedFinProduct (x ∘ Fin.castLE (show i.val≤n+1 by omega)))*x i.castSucc
    rw [ginibreOrderedFinProduct_prefix_succ (show i.val<n+1 by omega),mul_assoc]
    rfl

theorem measurable_ginibreClosedHeightReadout {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (n : ℕ) : Measurable (fun p : G × (Fin (n+1) → G) ↦ ginibreClosedHeightReadout p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact measurable_fst.mul ((measurable_ginibreOrderedFinProduct i.val).comp
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Fin.castLE i.isLt.le j)).comp measurable_snd))

end NHBandPoisson
