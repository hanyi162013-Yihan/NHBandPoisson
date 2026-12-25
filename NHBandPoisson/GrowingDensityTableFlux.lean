module

public import NHBandPoisson.KernelBalancedWitnessRows
public import NHBandPoisson.OpenGapSupport

/-! A supported table with equal row and column margins has no net
flux across any cut of the path. The two cells on each edge coincide. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem growingDensityTableFlux_eq_reverse {n : ℕ}
    (a : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hRow : ∀ i, (∑ j, B i j) = a i) (hCol : ∀ j, (∑ i, B i j) = a j)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → B i j = 0) (e : Fin n) :
    B e.castSucc e.succ = B e.succ e.castSucc := by
  let S : Finset (Fin (n+1)) := Finset.univ.filter fun i ↦ i.val ≤ e.val
  let T : Finset (Fin (n+1)) := Finset.univ.filter fun i ↦ ¬i.val ≤ e.val
  have hLeft : e.castSucc ∈ S := by simp [S]
  have hRight : e.succ ∈ T := by simp [T]
  have hSplit (A : Fin (n+1) → Fin (n+1) → ℕ) :
      (∑ i∈S,∑ j, A i j) = (∑ i∈S,∑ j∈S, A i j) + (∑ i∈S,∑ j∈T, A i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_filter_add_sum_filter_not (p := fun j : Fin (n+1) ↦ j.val ≤ e.val)
      (s := Finset.univ) (f := A i)).symm
  have hCut (A : Fin (n+1) → Fin (n+1) → ℕ)
      (hA : ∀ i j, ¬OpenAdjacent i j → A i j = 0) :
      (∑ i∈S,∑ j∈T, A i j) = A e.castSucc e.succ := by
    have hPair (i j : Fin (n+1)) (hi : i ∈ S) (hj : j ∈ T) (hij : OpenAdjacent i j) :
        i = e.castSucc ∧ j = e.succ := by
      have hi' : i.val ≤ e.val := (Finset.mem_filter.mp hi).2
      have hj' : ¬j.val ≤ e.val := (Finset.mem_filter.mp hj).2
      unfold OpenAdjacent at hij
      rcases hij with h | h | h
      · subst j
        exact (hj' hi').elim
      · constructor <;> apply Fin.ext <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
      · omega
    rw [Finset.sum_eq_single_of_mem e.castSucc hLeft]
    · apply Finset.sum_eq_single_of_mem e.succ hRight
      intro j hj hne
      exact hA _ _ (fun h ↦ hne (hPair _ _ hLeft hj h).2)
    · intro i hi hne
      exact Finset.sum_eq_zero fun j hj ↦ hA _ _ (fun h ↦ hne (hPair _ _ hi hj h).1)
  have hSwap : (∑ i∈S,∑ j∈S, B j i) = ∑ i∈S,∑ j∈S, B i j := Finset.sum_comm
  have hEq : (∑ i∈S,∑ j, B i j) = (∑ i∈S,∑ j, B j i) := by simp_rw [hRow,hCol]
  have hSuppT (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) : B j i = 0 :=
    hSupp _ _ (fun hh ↦ h (openAdjacent_comm.mpr hh))
  rw [hSplit B,hSplit (fun i j ↦ B j i),hSwap,hCut B hSupp,hCut (fun i j ↦ B j i) hSuppT] at hEq
  exact Nat.add_left_cancel hEq

theorem growingDensityTable_eq_transpose {n : ℕ}
    (a : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hRow : ∀ i, (∑ j, B i j) = a i) (hCol : ∀ j, (∑ i, B i j) = a j)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → B i j = 0) :
    ∀ i j, B i j = B j i := by
  intro i j
  by_cases h : OpenAdjacent i j
  · rcases h with he | he | he
    · subst j
      rfl
    · let e : Fin n := ⟨i.val,by have := j.isLt; omega⟩
      have hi : e.castSucc = i := Fin.ext rfl
      have hj : e.succ = j := Fin.ext (by exact he)
      rw [← hi,← hj]
      exact growingDensityTableFlux_eq_reverse a B hRow hCol hSupp e
    · let e : Fin n := ⟨j.val,by have := i.isLt; omega⟩
      have hj : e.castSucc = j := Fin.ext rfl
      have hi : e.succ = i := Fin.ext (by exact he)
      rw [← hi,← hj]
      exact (growingDensityTableFlux_eq_reverse a B hRow hCol hSupp e).symm
  · rw [hSupp _ _ h,hSupp _ _ (fun hj ↦ h (openAdjacent_comm.mpr hj))]

theorem growingDensityTable_diagonal_eq_sub_flux {n : ℕ}
    (a : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hRow : ∀ i, (∑ j, B i j) = a i)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → B i j = 0) (i : Fin (n+1)) :
    B i i = a i - ∑ j ∈ kernelPathNeighbors i, B i j := by
  have hSub : kernelPathNeighbors i ⊆ Finset.univ.erase i := by
    intro j hj
    have he : j ≠ i := fun h ↦ self_notMem_kernelPathNeighbors i (h ▸ hj)
    exact Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩
  have hSum : (∑ j ∈ Finset.univ.erase i, B i j) = ∑ j ∈ kernelPathNeighbors i, B i j := by
    symm
    apply Finset.sum_subset hSub
    intro j hj hn
    apply hSupp
    intro hh
    rcases hh with hh | hh | hh
    · exact (Finset.ne_of_mem_erase hj) hh.symm
    · exact hn (by simp [kernelPathNeighbors, hh])
    · exact hn (by simp [kernelPathNeighbors, hh])
  rw [← hRow i, ← Finset.sum_erase_add Finset.univ (B i) (Finset.mem_univ i),hSum]
  omega

end NHBandPoisson
