module

public import NHBandPoisson.GrowingDensityPinnedMarkedTables
public import NHBandPoisson.OpenKernelMarkedCoefficient

/-! The retained column factorials and the outward marked columns give
the full allocation table coefficient before reference normalization. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPinnedMarkedCellProduct (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : ℝ :=
  ∏ e : Fin n, (B (κ.val e) (growingDensityPinnedColumnOwner r e):ℝ)

theorem prod_factorial_growingDensityPinnedAddMarks (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) :
    (∏ p : Fin (n+1) × Fin (n+1), (growingDensityPinnedAddMarks r κ B p.1 p.2).factorial) =
      (∏ p : Fin (n+1) × Fin (n+1), (B p.1 p.2).factorial)*
        ∏ e : Fin n, growingDensityPinnedAddMarks r κ B (κ.val e) (growingDensityPinnedColumnOwner r e) := by
  let g := growingDensityPinnedColumnEquiv r
  let B' (i j : Fin (n+1)) := B i (g j)
  have hAdd (i j : Fin (n+1)) : pathAddMarks κ B' i j = growingDensityPinnedAddMarks r κ B i (g j) := by
    simp [pathAddMarks, growingDensityPinnedAddMarks, growingDensityPinnedMarkedCells, B', g]
  have hProd (f : Fin (n+1) → Fin (n+1) → ℕ) :
      (∏ p : Fin (n+1) × Fin (n+1), f p.1 (g p.2)) = (∏ p : Fin (n+1) × Fin (n+1), f p.1 p.2) := by
    simp only [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp g (f i)
  have h := prod_factorial_pathAddMarks κ B'
  simp only [hAdd, B'] at h
  rw [hProd (fun i j ↦ (growingDensityPinnedAddMarks r κ B i j).factorial),
    hProd (fun i j ↦ (B i j).factorial)] at h
  simpa only [g, growingDensityPinnedColumnEquiv_castSucc] using h

theorem tableFactorialWeight_growingDensityPinnedAddMarks (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (A T : Fin (n+1) → ℕ) (hA : ∀ b, kernelOrientationMultiplicity κ b ≤ A b)
    (B : Fin (n+1) → Fin (n+1) → ℕ) :
    ((∏ b, (A b).choose (kernelOrientationMultiplicity κ b) : ℕ) : ℝ)*
      (∏ b, ((kernelOrientationMultiplicity κ b).factorial:ℝ))*
      tableFactorialWeight (fun b ↦ A b-kernelOrientationMultiplicity κ b) T B =
    tableFactorialWeight A T (growingDensityPinnedAddMarks r κ B)*
      growingDensityPinnedMarkedCellProduct r κ (growingDensityPinnedAddMarks r κ B) := by
  let s := kernelOrientationMultiplicity κ
  let C : ℝ := ∏ b, ((A b).choose (s b):ℝ)
  let E : ℝ := ∏ b, ((s b).factorial:ℝ)
  let F : ℝ := ∏ b, ((A b-s b).factorial:ℝ)
  let G : ℝ := ∏ b, ((A b).factorial:ℝ)
  let H : ℝ := ∏ b, ((T b).factorial:ℝ)
  let D : ℝ := ∏ p : Fin (n+1) × Fin (n+1), ((B p.1 p.2).factorial:ℝ)
  let M := growingDensityPinnedMarkedCellProduct r κ (growingDensityPinnedAddMarks r κ B)
  have hRow : C*E*F=G := by
    unfold C E F G
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ ↦ by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hA b)
  have hProd : (∏ p : Fin (n+1) × Fin (n+1), ((growingDensityPinnedAddMarks r κ B p.1 p.2).factorial:ℝ)) = D*M := by
    unfold D M growingDensityPinnedMarkedCellProduct
    exact_mod_cast prod_factorial_growingDensityPinnedAddMarks r κ B
  have hM : 0 < M := by
    unfold M growingDensityPinnedMarkedCellProduct
    apply Finset.prod_pos
    intro e _
    simp only [growingDensityPinnedAddMarks, growingDensityPinnedMarkedCells_at_owner, ite_true, Nat.cast_add, Nat.cast_one]
    positivity
  unfold tableFactorialWeight
  rw [hProd, Nat.cast_prod]
  change C*E*(F*H/D) = G*H/(D*M)*M
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne', ← mul_div_assoc, ← mul_assoc, hRow]

theorem kernelRawOrientationTableCoefficient_eq_growingDensityPinnedMarked (r : Fin (n+1))
    (A T : Fin (n+1) → ℕ) (κ : OpenPathEdgeAssignment n) :
    let s := kernelOrientationMultiplicity κ
    kernelRawOrientationTableCoefficient A T κ =
      if ∀ b, s b ≤ A b then
        ∑ B ∈ growingDensityPinnedMarkedTables r κ (fun b ↦ A b-s b) T,
          tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B else 0 := by
  let s := kernelOrientationMultiplicity κ
  let S := canonicalSupportedTables (fun b ↦ A b-s b) T OpenAdjacent
  let U := growingDensityPinnedMarkedTables r κ (fun b ↦ A b-s b) T
  by_cases h : ∀ b, s b ≤ A b
  · dsimp only
    rw [ite_eq_left (show ∀ b, kernelOrientationMultiplicity κ b ≤ A b from h)]
    unfold kernelRawOrientationTableCoefficient kernelTransverseTableSum
    rw [Finset.mul_sum]
    change (∑ B ∈ S, ((∏ b, (A b).choose (s b):ℕ):ℝ)*(∏ b, ((s b).factorial:ℝ))*
      tableFactorialWeight (fun b ↦ A b-s b) T B) =
        ∑ B ∈ U, tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B
    rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort U]
    let e : ↥S ≃ ↥U := growingDensityPinnedMarkedTableEquiv r κ (fun b ↦ A b-s b) T
    rw [← Equiv.sum_comp e (fun B : ↥U ↦ tableFactorialWeight A T B.val*growingDensityPinnedMarkedCellProduct r κ B.val)]
    exact Finset.sum_congr rfl fun B _ ↦ tableFactorialWeight_growingDensityPinnedAddMarks r κ A T h B.val
  · dsimp only
    rw [ite_eq_right (show ¬∀ b, kernelOrientationMultiplicity κ b ≤ A b from h)]
    unfold kernelRawOrientationTableCoefficient
    simp only [not_forall, not_le] at h
    obtain ⟨b,hb⟩ := h
    have hp : (∏ b, (A b).choose (s b))=0 := Finset.prod_eq_zero (Finset.mem_univ b)
      (Nat.choose_eq_zero_of_lt hb)
    change (((∏ b, (A b).choose (s b):ℕ):ℝ)*_)*_ = 0
    rw [hp]
    simp

theorem growingDensityPinnedTransverseCapacity_add_mark {W : ℕ} (hW : 0 < W)
    (r : Fin (n+1)) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1) (j : Fin (n+1)) :
    kernelTransverseCapacity W l j+(if j=r then 0 else 1) = growingDensityPinnedTableCapacity W r l j := by
  unfold kernelTransverseCapacity growingDensityPinnedTableCapacity
  have h := hl j
  split <;> omega

private theorem growingDensityPinnedMarkedCellProduct_eq_zero_of_missing (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (h : ¬∀ i j, growingDensityPinnedMarkedCells r κ i j ≤ B i j) :
    growingDensityPinnedMarkedCellProduct r κ B = 0 := by
  push Not at h
  obtain ⟨i,j,hB⟩ := h
  have hj : j ≠ r := by
    intro he
    subst j
    rw [growingDensityPinnedMarkedCells_at_pin] at hB
    omega
  obtain ⟨e,he⟩ := exists_growingDensityPinnedColumnOwner r j hj
  rw [← he, growingDensityPinnedMarkedCells_at_owner] at hB
  split_ifs at hB with hI
  · unfold growingDensityPinnedMarkedCellProduct
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    have hz : B i (growingDensityPinnedColumnOwner r e)=0 := by omega
    rw [hI, hz, Nat.cast_zero]
  · omega

theorem kernelRawOrientationTableCoefficient_eq_growingDensityPinnedFullTables {W : ℕ}
    (hW : 0 < W) (r : Fin (n+1)) (l : Fin (n+1) → ℕ) (hl : ∀ b, l b ≤ W-1)
    (κ : OpenPathEdgeAssignment n) :
    let A := growingDensityPinnedTableCapacity W r l
    let T := kernelTransverseCapacity W l
    kernelRawOrientationTableCoefficient A T κ =
      ∑ B ∈ canonicalSupportedTables A A OpenAdjacent,
        tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B := by
  intro A T
  let s := kernelOrientationMultiplicity κ
  let D := canonicalSupportedTables A A OpenAdjacent
  let M (B : Fin (n+1) → Fin (n+1) → ℕ) := ∀ i j, growingDensityPinnedMarkedCells r κ i j ≤ B i j
  rw [kernelRawOrientationTableCoefficient_eq_growingDensityPinnedMarked r A T κ]
  change (if ∀ b, s b ≤ A b then
      ∑ B ∈ growingDensityPinnedMarkedTables r κ (fun b ↦ A b-s b) T,
        tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B else 0) =
    ∑ B ∈ D, tableFactorialWeight A T B*growingDensityPinnedMarkedCellProduct r κ B
  by_cases h : ∀ b, s b ≤ A b
  · rw [ite_eq_left h]
    have he : growingDensityPinnedMarkedTables r κ (fun b ↦ A b-s b) T = D.filter M := by
      unfold growingDensityPinnedMarkedTables D M
      rw [show (fun b ↦ A b-s b+s b) = A from funext fun b ↦ Nat.sub_add_cancel (h b),
        show (fun j ↦ T j+if j=r then 0 else 1)=A from
          funext (growingDensityPinnedTransverseCapacity_add_mark hW r l hl)]
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hm : M B
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, growingDensityPinnedMarkedCellProduct_eq_zero_of_missing r κ B hm, mul_zero]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hM : ¬ M B := by
      intro hm
      apply h
      intro b
      have hRow := (mem_canonicalSupportedTables A A OpenAdjacent B).mp hB |>.1
      change kernelOrientationMultiplicity κ b ≤ A b
      rw [← sum_growingDensityPinnedMarkedCells_row r κ b, ← hRow b]
      exact Finset.sum_le_sum fun j _ ↦ hm b j
    rw [growingDensityPinnedMarkedCellProduct_eq_zero_of_missing r κ B hM, mul_zero]

end NHBandPoisson
