module

public import NHBandPoisson.KernelAllocationWeight
public import Mathlib.Algebra.BigOperators.Fin

/-! A balanced symmetric allocation table for the lower bound in Appendix D. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def kernelPathNeighbors {n : ℕ} (k : Fin (n+1)) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun j ↦ j.val+1 = k.val ∨ k.val+1 = j.val

theorem self_notMem_kernelPathNeighbors {n : ℕ} (k : Fin (n+1)) :
    k ∉ kernelPathNeighbors k := by
  simp [kernelPathNeighbors]

theorem mem_kernelPathNeighbors_comm {n : ℕ} (k j : Fin (n+1)) :
    j ∈ kernelPathNeighbors k ↔ k ∈ kernelPathNeighbors j := by
  simp [kernelPathNeighbors, or_comm]

theorem card_kernelPathNeighbors_le_two {n : ℕ} (k : Fin (n+1)) :
    (kernelPathNeighbors k).card ≤ 2 := by
  let L := Finset.univ.filter (fun j : Fin (n+1) ↦ j.val+1 = k.val)
  let R := Finset.univ.filter (fun j : Fin (n+1) ↦ k.val+1 = j.val)
  have hL : L.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j l hj hl
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    apply Fin.ext
    omega
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j l hj hl
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    apply Fin.ext
    omega
  have h : kernelPathNeighbors k = L ∪ R := by ext j; simp [kernelPathNeighbors, L, R]
  rw [h]
  exact (Finset.card_union_le L R).trans (by omega)

def kernelAllocationCapacity {n : ℕ} (a₀ : ℕ) (k : Fin (n+1)) : ℕ :=
  a₀ - if k = Fin.last n then 1 else 0

/-- A table with uniform counts on every adjacent pair and diagonal entries
that fill the prescribed margins. -/
def kernelSymmetricAllocation {n : ℕ} (a₀ : ℕ) (k j : Fin (n+1)) : ℕ :=
  if j = k then kernelAllocationCapacity a₀ k - (kernelPathNeighbors k).card * (a₀/3)
  else if j ∈ kernelPathNeighbors k then a₀/3 else 0

theorem kernelSymmetricAllocation_comm {n a₀ : ℕ} (k j : Fin (n+1)) :
    kernelSymmetricAllocation a₀ k j = kernelSymmetricAllocation a₀ j k := by
  by_cases hj : j = k
  · subst j
    rfl
  · simp only [kernelSymmetricAllocation, ite_eq_right hj, ite_eq_right (Ne.symm hj),
      mem_kernelPathNeighbors_comm k j]

theorem kernelSymmetricAllocation_rowMargin {n a₀ : ℕ} (ha : 3 ≤ a₀) (k : Fin (n+1)) :
    (∑ j, kernelSymmetricAllocation a₀ k j) = kernelAllocationCapacity a₀ k := by
  let N := kernelPathNeighbors k
  let b := a₀ / 3
  have hN : N.card ≤ 2 := card_kernelPathNeighbors_le_two k
  have hb : N.card * b ≤ kernelAllocationCapacity a₀ k := by
    calc
      _ ≤ 2 * b := Nat.mul_le_mul_right _ hN
      _ ≤ _ := by
        dsimp only [b, kernelAllocationCapacity]
        split <;> omega
  have hSub : N ⊆ Finset.univ.erase k := by
    intro j hj
    have hne : j ≠ k := by
      intro h
      subst j
      exact self_notMem_kernelPathNeighbors k hj
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have hdiag : kernelSymmetricAllocation a₀ k k = kernelAllocationCapacity a₀ k - N.card*b := by
    simp [kernelSymmetricAllocation, N, b]
  rw [hdiag]
  have hsum : (∑ j ∈ Finset.univ.erase k, kernelSymmetricAllocation a₀ k j) = N.card*b := by
    rw [← Finset.sum_subset hSub (fun j hj hnj ↦ by
      simp [kernelSymmetricAllocation, Finset.ne_of_mem_erase hj, show j ∉ kernelPathNeighbors k from hnj])]
    calc
      _ = ∑ _ ∈ N, b := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne := Finset.ne_of_mem_erase (hSub hj)
        exact by simp [kernelSymmetricAllocation, hne, show j ∈ kernelPathNeighbors k from hj, b]
      _ = _ := by simp
  rw [hsum]
  omega

theorem kernelSymmetricAllocation_columnMargin {n a₀ : ℕ} (ha : 3 ≤ a₀) (j : Fin (n+1)) :
    (∑ k, kernelSymmetricAllocation a₀ k j) = kernelAllocationCapacity a₀ j := by
  simp_rw [kernelSymmetricAllocation_comm (j := j)]
  exact kernelSymmetricAllocation_rowMargin ha j

theorem kernelSymmetricAllocation_zero_of_offPath {n a₀ : ℕ} {k j : Fin (n+1)}
    (he : j ≠ k) (hj : j ∉ kernelPathNeighbors k) :
    kernelSymmetricAllocation a₀ k j = 0 := by
  simp [kernelSymmetricAllocation, he, hj]

theorem kernelSymmetricAllocation_edge {n a₀ : ℕ} (e : Fin n) :
    kernelSymmetricAllocation a₀ e.succ e.castSucc = a₀/3 := by
  have hne : e.castSucc ≠ e.succ := by simp [Fin.ext_iff]
  have hm : e.castSucc ∈ kernelPathNeighbors e.succ := by simp [kernelPathNeighbors]
  simp [kernelSymmetricAllocation, hne, hm]

end NHBandPoisson
