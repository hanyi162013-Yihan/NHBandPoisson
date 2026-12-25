module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Perm.Basic

/-! Capped distance to defects on a cycle is one-Lipschitz, and the
number of sites within a fixed radius is linear in that radius. -/

@[expose] public section

namespace NHBandPoisson

variable {J : Type*} [DecidableEq J]

def crossoverSourcePositiveDefectDistance (e : Equiv.Perm J) (D : Finset J) : ℕ → J → ℕ
  | 0, _ => 0
  | n+1, i => if i ∈ D then 0 else
      1 + min (crossoverSourcePositiveDefectDistance e D n (e i))
        (crossoverSourcePositiveDefectDistance e D n (e.symm i))

local notation "distD" => crossoverSourcePositiveDefectDistance

theorem crossoverSourcePositiveDefectDistance_le_cap (e : Equiv.Perm J) (D : Finset J) (n : ℕ) (i : J) :
    distD e D n i ≤ n := by
  induction n generalizing i with
  | zero => simp [crossoverSourcePositiveDefectDistance]
  | succ n ih =>
    by_cases hi : i ∈ D
    · simp [crossoverSourcePositiveDefectDistance,hi]
    · simp only [crossoverSourcePositiveDefectDistance,ite_eq_right hi]
      exact (show 1 + min (distD e D n (e i)) (distD e D n (e.symm i)) ≤ 1+n from
        Nat.add_le_add_left ((min_le_left _ _).trans (ih (e i))) _).trans_eq (Nat.add_comm _ _)

theorem crossoverSourcePositiveDefectDistance_eq_zero_of_mem
    (e : Equiv.Perm J) (D : Finset J) (n : ℕ) {i : J} (hi : i ∈ D) : distD e D n i=0 := by
  cases n <;> simp [crossoverSourcePositiveDefectDistance,hi]

theorem crossoverSourcePositiveDefectDistance_mono_succ (e : Equiv.Perm J) (D : Finset J) (n : ℕ) (i : J) :
    distD e D n i ≤ distD e D (n+1) i := by
  induction n generalizing i with
  | zero => simp [crossoverSourcePositiveDefectDistance]
  | succ n ih =>
    by_cases hi : i ∈ D
    · simp [crossoverSourcePositiveDefectDistance,hi]
    · have h := min_le_min (ih (e i)) (ih (e.symm i))
      change (if i ∈ D then 0 else 1 + min (distD e D n (e i)) (distD e D n (e.symm i))) ≤
        (if i ∈ D then 0 else 1 + min (distD e D (n+1) (e i)) (distD e D (n+1) (e.symm i)))
      rw [ite_eq_right hi,ite_eq_right hi]
      exact Nat.add_le_add_left h 1

theorem crossoverSourcePositiveDefectDistance_edge (e : Equiv.Perm J) (D : Finset J) (n : ℕ) (i : J) :
    distD e D n i ≤ distD e D n (e i)+1 ∧ distD e D n (e i) ≤ distD e D n i+1 := by
  cases n with
  | zero => simp [crossoverSourcePositiveDefectDistance]
  | succ n =>
    have hStep (j : J) : distD e D (n+1) j ≤ distD e D n (e j)+1 ∧
        distD e D (n+1) j ≤ distD e D n (e.symm j)+1 := by
      by_cases hj : j ∈ D
      · simp [crossoverSourcePositiveDefectDistance,hj]
      · simp only [crossoverSourcePositiveDefectDistance,ite_eq_right hj]
        rw [Nat.add_comm 1]
        exact ⟨Nat.add_le_add_right (min_le_left _ _) 1,Nat.add_le_add_right (min_le_right _ _) 1⟩
    have hRev := (hStep (e i)).2
    rw [e.symm_apply_apply] at hRev
    exact ⟨(hStep i).1.trans (Nat.add_le_add_right (crossoverSourcePositiveDefectDistance_mono_succ e D n (e i)) 1),
      hRev.trans (Nat.add_le_add_right (crossoverSourcePositiveDefectDistance_mono_succ e D n i) 1)⟩

private theorem exists_zpow_mem_of_crossoverSourcePositiveDefectDistance_lt_cap
    (e : Equiv.Perm J) (D : Finset J) (n : ℕ) {i : J} (hi : distD e D n i < n) :
    ∃ t : ℤ, t.natAbs ≤ distD e D n i ∧ (e^t) i ∈ D := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    by_cases h : i ∈ D
    · exact ⟨0,by simp,by simpa only [zpow_zero,Equiv.Perm.one_apply] using h⟩
    · let A := distD e D n (e i)
      let B := distD e D n (e.symm i)
      have hEq : distD e D (n+1) i = 1 + min A B := by simp only [crossoverSourcePositiveDefectDistance,ite_eq_right h,A,B]
      rw [hEq] at hi ⊢
      by_cases hab : A ≤ B
      · rw [min_eq_left hab] at hi ⊢
        obtain ⟨t,ht,hD⟩ := ih (i := e i) (by change A<n; omega)
        refine ⟨t+1,(Int.natAbs_add_le _ _).trans (by change t.natAbs+1≤1+A; omega),?_⟩
        simpa only [zpow_add,zpow_one,Equiv.Perm.mul_apply] using hD
      · rw [min_eq_right (le_of_not_ge hab)] at hi ⊢
        obtain ⟨t,ht,hD⟩ := ih (i := e.symm i) (by change B<n; omega)
        refine ⟨t+(-1),(Int.natAbs_add_le _ _).trans (by change t.natAbs+1≤1+B; omega),?_⟩
        simpa only [zpow_add,zpow_neg_one,Equiv.Perm.inv_def,Equiv.Perm.mul_apply] using hD

theorem card_crossoverSourcePositiveDefectDistance_lt_cap [Fintype J]
    (e : Equiv.Perm J) (D : Finset J) (n : ℕ) :
    (Finset.univ.filter fun i ↦ distD e D n i < n).card ≤ (2*n+1)*D.card := by
  let B := Finset.Icc (-(n:ℤ)) (n:ℤ)
  let C (t : ℤ) := D.map ((e^t).symm.toEmbedding)
  have hSub : (Finset.univ.filter fun i ↦ distD e D n i < n) ⊆ B.biUnion C := by
    intro i hi
    obtain ⟨t,ht,hD⟩ := exists_zpow_mem_of_crossoverSourcePositiveDefectDistance_lt_cap e D n
      (Finset.mem_filter.mp hi).2
    have ht' : t ∈ B := by
      refine Finset.mem_Icc.mpr ?_
      have hh : t.natAbs < n := ht.trans_lt (Finset.mem_filter.mp hi).2
      omega
    exact Finset.mem_biUnion.mpr ⟨t,ht',Finset.mem_map.mpr ⟨(e^t) i,hD,(e^t).symm_apply_apply i⟩⟩
  have hBound := Finset.card_biUnion_le_card_mul B C D.card (fun t _ ↦ (Finset.card_map _).le)
  have hCard : B.card = 2*n+1 := by unfold B; rw [Int.card_Icc]; omega
  exact (Finset.card_le_card hSub).trans (hCard ▸ hBound)

end NHBandPoisson
