module

public import NHBandPoisson.KernelAllocationTable
public import NHBandPoisson.PathAllocationSlots

/-! The symmetric witness has nearly balanced nominal counts in its
interior rows and exact support and margins at the endpoints. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

theorem kernelSymmetricAllocation_openSupport (a₀ : ℕ) (b j : Fin (n+1)) (h : ¬OpenAdjacent b j) :
    kernelSymmetricAllocation a₀ b j=0 := by
  apply kernelSymmetricAllocation_zero_of_offPath (fun e ↦ h (.inl e.symm))
  intro hN
  have hh := (Finset.mem_filter.mp hN).2
  exact h (.inr (hh.symm))

theorem sum_kernelSymmetricNominalRow (a₀ : ℕ) (ha : 3 ≤ a₀) (b : Fin (n+1)) :
    ∑ j : Fin 3, pathNominalRow (kernelSymmetricAllocation a₀) b j = kernelAllocationCapacity a₀ b := by
  rw [sum_pathNominalRow _ _ (kernelSymmetricAllocation_openSupport a₀ b), kernelSymmetricAllocation_rowMargin ha]

theorem kernelSymmetricNominalRow_left (a₀ : ℕ) (b : Fin (n+1)) (h : b≠0) :
    pathNominalRow (kernelSymmetricAllocation a₀) b 0 = a₀/3 := by
  have hb : 0 < b.val := by
    by_contra! h0
    exact h (Fin.ext (by simpa using (Nat.eq_zero_of_le_zero h0)))
  have hSlot : (0 : Fin 3) ∈ openPathSlots b := by simp [openPathSlots,hb]
  have hv : (pathNominalColumn b 0).val=b.val-1 := by simp [pathNominalColumn]
  have hn : pathNominalColumn b 0≠b := by
    intro he
    have hVal := congrArg Fin.val he
    rw [hv] at hVal
    omega
  have hm : pathNominalColumn b 0 ∈ kernelPathNeighbors b := by
    unfold kernelPathNeighbors
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inl ?_⟩
    rw [hv]
    omega
  simp [pathNominalRow,hSlot,kernelSymmetricAllocation,hn,hm]

theorem kernelSymmetricNominalRow_right (a₀ : ℕ) (b : Fin (n+1)) (h : b≠Fin.last n) :
    pathNominalRow (kernelSymmetricAllocation a₀) b 2 = a₀/3 := by
  have hb : b.val<n := pathBond_val_lt_of_ne_last b h
  have hSlot : (2 : Fin 3) ∈ openPathSlots b := by simp [openPathSlots,hb]
  have hv : (pathNominalColumn b 2).val=b.val+1 := by simp [pathNominalColumn,hb]
  have hn : pathNominalColumn b 2≠b := by
    intro he
    have hVal := congrArg Fin.val he
    rw [hv] at hVal
    omega
  have hm : pathNominalColumn b 2 ∈ kernelPathNeighbors b := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hv.symm⟩
  simp [pathNominalRow,hSlot,kernelSymmetricAllocation,hn,hm]

/-- Both outward cells equal the integer third of the capacity. The
remaining central cell is at most two above the real balanced level. -/
theorem kernelSymmetricNominalRow_nearBalanced (a₀ : ℕ) (ha : 3 ≤ a₀) (b : Fin (n+1))
    (h0 : b≠0) (hN : b≠Fin.last n) (j : Fin 3) :
    (pathNominalRow (kernelSymmetricAllocation a₀) b j : ℝ) ≤ (a₀ : ℝ)/3+2 := by
  let c := pathNominalRow (kernelSymmetricAllocation a₀) b
  have hL : c 0=a₀/3 := kernelSymmetricNominalRow_left a₀ b h0
  have hR : c 2=a₀/3 := kernelSymmetricNominalRow_right a₀ b hN
  have hSum : (∑ j : Fin 3, c j)=a₀ := by
    simpa [c,kernelAllocationCapacity,hN] using sum_kernelSymmetricNominalRow a₀ ha b
  rw [Fin.sum_univ_three,hL,hR] at hSum
  have hS : (((a₀/3 : ℕ) : ℝ)+(c 1 : ℝ)+((a₀/3 : ℕ) : ℝ))=(a₀ : ℝ) := by exact_mod_cast hSum
  have hU : (3 : ℝ)*((a₀/3 : ℕ) : ℝ) ≤ a₀ := by
    exact_mod_cast (show 3*(a₀/3) ≤ a₀ by omega)
  have hL' : (a₀ : ℝ) ≤ 3*((a₀/3 : ℕ) : ℝ)+2 := by
    exact_mod_cast (show a₀ ≤ 3*(a₀/3)+2 by omega)
  change (c j : ℝ)≤_
  fin_cases j
  · change (c 0 : ℝ) ≤ _
    rw [hL]
    linarith only [hU]
  · change (c 1 : ℝ) ≤ _
    linarith only [hS,hL']
  · change (c 2 : ℝ) ≤ _
    rw [hR]
    linarith only [hU]

end NHBandPoisson
