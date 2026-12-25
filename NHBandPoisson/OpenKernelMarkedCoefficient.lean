module

public import NHBandPoisson.OpenKernelGroupedForced
public import NHBandPoisson.KernelTableCoefficients

/-! Replace the transverse allocations by the full tables, including the
marked path bonds. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

theorem kernelRawOrientationTableCoefficient_eq_marked (A T : Fin (n+1) → ℕ)
    (κ : OpenPathEdgeAssignment n) :
    let r := kernelOrientationMultiplicity κ
    kernelRawOrientationTableCoefficient A T κ =
      if ∀ b, r b ≤ A b then
        ∑ B ∈ canonicalMarkedTables κ (fun b ↦ A b-r b) T,
          tableFactorialWeight A T B * pathMarkedCellProduct κ B else 0 := by
  let r := kernelOrientationMultiplicity κ
  let C := canonicalSupportedTables (fun b ↦ A b-r b) T OpenAdjacent
  let F := canonicalMarkedTables κ (fun b ↦ A b-r b) T
  by_cases h : ∀ b, r b≤A b
  · dsimp only
    rw [ite_eq_left (show ∀ b, kernelOrientationMultiplicity κ b ≤ A b from h)]
    unfold kernelRawOrientationTableCoefficient kernelTransverseTableSum
    rw [Finset.mul_sum]
    change (∑ B ∈ C, ((∏ b, (A b).choose (r b) : ℕ) : ℝ) * (∏ b, ((r b).factorial : ℝ)) *
        tableFactorialWeight (fun b ↦ A b-r b) T B) =
      ∑ B ∈ F, tableFactorialWeight A T B * pathMarkedCellProduct κ B
    rw [← Finset.sum_coe_sort C, ← Finset.sum_coe_sort F]
    let e : ↥C ≃ ↥F := pathMarkedTableEquiv κ (fun b ↦ A b-r b) T
    rw [← Equiv.sum_comp e (fun B : ↥F ↦ tableFactorialWeight A T B.val * pathMarkedCellProduct κ B.val)]
    exact Finset.sum_congr rfl fun B _ ↦ tableFactorialWeight_addMarks κ A T h B.val
  · dsimp only
    rw [ite_eq_right (show ¬∀ b, kernelOrientationMultiplicity κ b ≤ A b from h)]
    simp only [not_forall,not_le] at h
    obtain ⟨b,hb⟩ := h
    have hchoose := Nat.choose_eq_zero_of_lt hb
    have hp : (∏ b, (A b).choose (r b))=0 := Finset.prod_eq_zero (Finset.mem_univ b) hchoose
    change ((∏ b, (A b).choose (r b) : ℕ) : ℝ) * (∏ b, ((r b).factorial : ℝ)) *
      kernelTransverseTableSum (fun b ↦ A b-r b) T = 0
    rw [hp]
    simp

noncomputable def kernelMarkedFullTables (W : ℕ) (l : Fin (n+1) → ℕ) (κ : OpenPathEdgeAssignment n) :
    Finset (Fin (n+1) → Fin (n+1) → ℕ) :=
  (canonicalSupportedTables (kernelFullRowCapacity W l) (kernelFullRowCapacity W l) OpenAdjacent).filter
    (fun B ↦ ∀ i j, pathMarkedCells κ i j ≤ B i j)

theorem kernelTransverseCapacity_add_mark (hW : 0 < W) (l : Fin (n+1) → ℕ)
    (hl : ∀ b, l b ≤ W-1) (j : Fin (n+1)) :
    kernelTransverseCapacity W l j + (if j=Fin.last n then 0 else 1) = kernelFullRowCapacity W l j := by
  unfold kernelTransverseCapacity kernelFullRowCapacity
  have h := hl j
  split_ifs <;> omega

/-- The canonical marked sum has the same full margin in each direction.
If the orientation requests too many rows in a block the table set is empty. -/
theorem kernelRawOrientationTableCoefficient_eq_fullTables {W : ℕ} (hW : 0 < W)
    (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) (κ : OpenPathEdgeAssignment n) :
    let A := kernelFullRowCapacity W l
    let T := kernelTransverseCapacity W l
    kernelRawOrientationTableCoefficient A T κ = ∑ B ∈ kernelMarkedFullTables W l κ,
      tableFactorialWeight A T B * pathMarkedCellProduct κ B := by
  let A := kernelFullRowCapacity W l
  let T := kernelTransverseCapacity W l
  let r := kernelOrientationMultiplicity κ
  dsimp only
  rw [kernelRawOrientationTableCoefficient_eq_marked]
  by_cases h : ∀ b, r b≤A b
  · rw [ite_eq_left (show ∀ b, kernelOrientationMultiplicity κ b ≤ kernelFullRowCapacity W l b from h)]
    have hr : (fun b ↦ A b-r b+r b)=A := funext fun b ↦ Nat.sub_add_cancel (h b)
    have hc : (fun b ↦ T b + if b=Fin.last n then 0 else 1)=A :=
      funext (kernelTransverseCapacity_add_mark hW l hl)
    have he : canonicalMarkedTables κ (fun b ↦ A b-r b) T = kernelMarkedFullTables W l κ := by
      unfold canonicalMarkedTables kernelMarkedFullTables
      change (canonicalSupportedTables (fun b ↦ A b-r b+r b)
        (fun b ↦ T b+if b=Fin.last n then 0 else 1) OpenAdjacent).filter _ = _
      rw [hr,hc]
    rw [he]
  · rw [ite_eq_right (show ¬∀ b, kernelOrientationMultiplicity κ b ≤ kernelFullRowCapacity W l b from h)]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    obtain ⟨hB,hM⟩ := Finset.mem_filter.mp hB
    have hr := (mem_canonicalSupportedTables A A OpenAdjacent B).mp hB |>.1
    exfalso
    apply h
    intro b
    have hb : ∑ j, pathMarkedCells κ b j ≤ ∑ j, B b j := Finset.sum_le_sum (fun j _ ↦ hM b j)
    rwa [sum_pathMarkedCells_row,hr b] at hb

end NHBandPoisson
