module

public import NHBandPoisson.PathMarkedTables
public import NHBandPoisson.KernelAllocationWeight

/-! The factorial coefficient contributed by the labeled amplitude rows,
transverse assignments, and marked path columns. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathMarkedCellProduct (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : ℝ :=
  ∏ e : Fin n, (B (κ.val e) e.castSucc : ℝ)

theorem pathMarkedCellProduct_addMarks_pos (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : 0 < pathMarkedCellProduct κ (pathAddMarks κ B) := by
  unfold pathMarkedCellProduct
  apply Finset.prod_pos
  intro e _
  simp only [pathAddMarks,pathMarkedCells_at_castSucc,ite_true,Nat.cast_add,Nat.cast_one]
  positivity

/-- The three row factorials collapse to the factorial of the full row
margin. The marked columns replace each marked cell denominator by the
full cell factorial and multiply by that cell's occupancy. -/
theorem tableFactorialWeight_addMarks (κ : OpenPathEdgeAssignment n)
    (A T : Fin (n+1) → ℕ) (hA : ∀ b, kernelOrientationMultiplicity κ b ≤ A b)
    (B : Fin (n+1) → Fin (n+1) → ℕ) :
    ((∏ b, (A b).choose (kernelOrientationMultiplicity κ b) : ℕ) : ℝ) *
      (∏ b, ((kernelOrientationMultiplicity κ b).factorial : ℝ)) *
      tableFactorialWeight (fun b ↦ A b-kernelOrientationMultiplicity κ b) T B =
    tableFactorialWeight A T (pathAddMarks κ B) * pathMarkedCellProduct κ (pathAddMarks κ B) := by
  let r := kernelOrientationMultiplicity κ
  let C : ℝ := ∏ b, ((A b).choose (r b) : ℝ)
  let E : ℝ := ∏ b, ((r b).factorial : ℝ)
  let F : ℝ := ∏ b, ((A b-r b).factorial : ℝ)
  let G : ℝ := ∏ b, ((A b).factorial : ℝ)
  let H : ℝ := ∏ b, ((T b).factorial : ℝ)
  let D : ℝ := ∏ p : Fin (n+1) × Fin (n+1), ((B p.1 p.2).factorial : ℝ)
  let M := pathMarkedCellProduct κ (pathAddMarks κ B)
  have hr : C*E*F=G := by
    unfold C E F G
    simp_rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hA b)
  have hD : (∏ p : Fin (n+1) × Fin (n+1), ((pathAddMarks κ B p.1 p.2).factorial : ℝ)) = D*M := by
    unfold D M pathMarkedCellProduct
    exact_mod_cast prod_factorial_pathAddMarks κ B
  have hM : M ≠ 0 := (pathMarkedCellProduct_addMarks_pos κ B).ne'
  unfold tableFactorialWeight
  rw [hD,Nat.cast_prod]
  change C*E*(F*H/D) = G*H/(D*M)*M
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM,← mul_div_assoc,← mul_assoc,hr]

end NHBandPoisson
