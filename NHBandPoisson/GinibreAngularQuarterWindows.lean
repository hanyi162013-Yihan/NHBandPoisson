module

public import NHBandPoisson.GinibreCyclicAngularWindow
public import Mathlib.Tactic.FinCases

/-! Four consecutive sets of readouts, each extended by a quarter
cycle of input memory, fit in windows of at most two thirds of the ring. -/

@[expose] public noncomputable section

open scoped BigOperators
open Fin.NatCast

namespace NHBandPoisson

def ginibreAngularQuarterEdge (L s : ℕ) : ℕ := s*L/4

def ginibreAngularQuarterLength (L : ℕ) (s : Fin 4) : ℕ :=
  ginibreAngularQuarterEdge L (s.val+1) - ginibreAngularQuarterEdge L s.val

theorem monotone_ginibreAngularQuarterEdge (L : ℕ) : Monotone (ginibreAngularQuarterEdge L) :=
  fun _ _ h ↦ Nat.div_le_div_right (Nat.mul_le_mul_right L h)

theorem ginibreAngularQuarterLength_le (L : ℕ) (s : Fin 4) :
    ginibreAngularQuarterLength L s ≤ L/4+1 := by
  fin_cases s <;>
    simp only [ginibreAngularQuarterLength,ginibreAngularQuarterEdge,
      Nat.zero_mul,Nat.zero_div,Nat.succ_mul] <;> omega

theorem ginibreAngularQuarterWindow_le (L : ℕ) (s : Fin 4) (hL : 8 ≤ L) :
    3*(L/4+ginibreAngularQuarterLength L s) ≤ 2*L := by
  have h := ginibreAngularQuarterLength_le L s
  omega

theorem ginibreAngularQuarterEdge_add_length (L : ℕ) (s : Fin 4) :
    ginibreAngularQuarterEdge L s.val + ginibreAngularQuarterLength L s =
      ginibreAngularQuarterEdge L (s.val+1) :=
  Nat.add_sub_of_le (monotone_ginibreAngularQuarterEdge L (by omega))

theorem ginibreAngularQuarterEdge_succ_le (L : ℕ) (s : Fin 4) :
    ginibreAngularQuarterEdge L (s.val+1) ≤ L := by
  have h := monotone_ginibreAngularQuarterEdge L (show s.val+1 ≤ 4 by omega)
  have he : ginibreAngularQuarterEdge L 4 = L := by simp [ginibreAngularQuarterEdge]
  exact h.trans_eq he

private theorem sum_range_sum_Ico_consecutive {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (e : ℕ → ℕ) (he : Monotone e) (n : ℕ) :
    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.Ico (e s) (e (s+1)), f i) =
      ∑ i ∈ Finset.Ico (e 0) (e n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_Ico_consecutive _ (he (Nat.zero_le _)) (he (Nat.le_succ _))]

theorem sum_range_eq_ginibreAngularQuarterSums {A : Type*} [AddCommMonoid A]
    (L : ℕ) (f : ℕ → A) :
    (∑ i ∈ Finset.range L, f i) =
      ∑ s : Fin 4, ∑ i ∈ Finset.range (ginibreAngularQuarterLength L s),
        f (ginibreAngularQuarterEdge L s.val+i) := by
  have h := sum_range_sum_Ico_consecutive f (ginibreAngularQuarterEdge L)
    (monotone_ginibreAngularQuarterEdge L) 4
  rw [show ginibreAngularQuarterEdge L 0=0 by simp [ginibreAngularQuarterEdge],
    show ginibreAngularQuarterEdge L 4=L by simp [ginibreAngularQuarterEdge],
    Nat.Ico_zero_eq_range] at h
  rw [← h,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range]
  rfl

variable {L : ℕ} [NeZero L]

def ginibreAngularQuarterWindowStart (s : Fin 4) : Fin L :=
  (↑(ginibreAngularQuarterEdge L s.val) : Fin L) - ↑(L/4 : ℕ)

theorem ginibreCyclicWindowIndex_ginibreAngularQuarter (s : Fin 4)
    (hm : L/4+ginibreAngularQuarterLength L s ≤ L)
    (j : Fin (ginibreAngularQuarterLength L s)) :
    ginibreCyclicWindowIndex hm (ginibreAngularQuarterWindowStart s)
      ⟨L/4+j.val,by omega⟩ =
      ↑(ginibreAngularQuarterEdge L s.val+j.val : ℕ) := by
  have hj : L/4+j.val < L := by omega
  have hc : Fin.castLE hm (⟨L/4+j.val,by omega⟩ : Fin (L/4+ginibreAngularQuarterLength L s)) =
      ↑(L/4+j.val : ℕ) := (Fin.natCast_eq_mk hj).symm
  simp only [ginibreCyclicWindowIndex,finCycle_apply,ginibreAngularQuarterWindowStart,hc,Nat.cast_add]
  abel

def ginibreAngularQuarterReadout (L : ℕ) (s : Fin 4) :
    Fin (ginibreAngularQuarterLength L s) ↪ Fin (L/4+ginibreAngularQuarterLength L s) where
  toFun j := ⟨L/4+j.val,by omega⟩
  inj' := by
    intro i j h
    have hval := congrArg Fin.val h
    apply Fin.ext
    exact Nat.add_left_cancel hval

def ginibreAngularQuarterReadouts (L : ℕ) (s : Fin 4) :
    Finset (Fin (L/4+ginibreAngularQuarterLength L s)) :=
  Finset.univ.map (ginibreAngularQuarterReadout L s)

theorem ginibreAngularQuarterReadouts_ge {L : ℕ} {s : Fin 4}
    {i : Fin (L/4+ginibreAngularQuarterLength L s)} (hi : i ∈ ginibreAngularQuarterReadouts L s) :
    L/4 ≤ i.val := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact Nat.le_add_right _ _

theorem sum_eq_ginibreAngularQuarterWindowSums {A : Type*} [AddCommMonoid A] (f : Fin L → A)
    (hm : ∀ s : Fin 4, L/4+ginibreAngularQuarterLength L s ≤ L) :
    (∑ i, f i) = ∑ s : Fin 4, ∑ i ∈ ginibreAngularQuarterReadouts L s,
      f (ginibreCyclicWindowIndex (hm s) (ginibreAngularQuarterWindowStart s) i) := by
  let F (j : ℕ) := f (j : Fin L)
  calc
    _ = ∑ j ∈ Finset.range L, F j := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [F]
    _ = ∑ s : Fin 4, ∑ j ∈ Finset.range (ginibreAngularQuarterLength L s),
        F (ginibreAngularQuarterEdge L s.val+j) := sum_range_eq_ginibreAngularQuarterSums L F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Fin.sum_univ_eq_sum_range,ginibreAngularQuarterReadouts,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change f (↑(ginibreAngularQuarterEdge L s.val+j.val)) =
        f (ginibreCyclicWindowIndex (hm s) (ginibreAngularQuarterWindowStart s) ⟨L/4+j.val,by omega⟩)
      rw [ginibreCyclicWindowIndex_ginibreAngularQuarter]

end NHBandPoisson
