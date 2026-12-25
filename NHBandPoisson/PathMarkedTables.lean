module

public import NHBandPoisson.OpenKernelAmplitudeFactors
public import NHBandPoisson.CanonicalAllocationTables

/-! Mark the column of each directed path bond in its allocation table. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def pathMarkedCells (κ : OpenPathEdgeAssignment n) (i j : Fin (n+1)) : ℕ :=
  ∑ e : Fin n, if κ.val e=i ∧ e.castSucc=j then 1 else 0

theorem pathMarkedCells_at_castSucc (κ : OpenPathEdgeAssignment n) (i : Fin (n+1)) (e : Fin n) :
    pathMarkedCells κ i e.castSucc = if κ.val e=i then 1 else 0 := by
  unfold pathMarkedCells
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    have hn : j.castSucc ≠ e.castSucc := fun h ↦ hj (Fin.castSucc_injective n h)
    simp [hn]
  · simp

theorem pathMarkedCells_at_last (κ : OpenPathEdgeAssignment n) (i : Fin (n+1)) :
    pathMarkedCells κ i (Fin.last n) = 0 := by
  unfold pathMarkedCells
  exact Finset.sum_eq_zero fun e _ ↦ by simp [pathBond_castSucc_ne_last e]

theorem sum_pathMarkedCells_row (κ : OpenPathEdgeAssignment n) (i : Fin (n+1)) :
    ∑ j, pathMarkedCells κ i j = kernelOrientationMultiplicity κ i := by
  unfold pathMarkedCells kernelOrientationMultiplicity
  rw [Fintype.card_subtype,Finset.card_filter,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hi : κ.val e=i <;> simp [hi]

theorem sum_pathMarkedCells_castSucc_col (κ : OpenPathEdgeAssignment n) (e : Fin n) :
    ∑ i, pathMarkedCells κ i e.castSucc = 1 := by
  simp only [pathMarkedCells_at_castSucc,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem sum_pathMarkedCells_last_col (κ : OpenPathEdgeAssignment n) :
    ∑ i, pathMarkedCells κ i (Fin.last n) = 0 := by
  simp only [pathMarkedCells_at_last,Finset.sum_const_zero]

theorem pathMarkedCells_zero_off_support (κ : OpenPathEdgeAssignment n) (i j : Fin (n+1))
    (h : ¬OpenAdjacent i j) : pathMarkedCells κ i j = 0 := by
  unfold pathMarkedCells
  apply Finset.sum_eq_zero
  intro e _
  apply ite_eq_right
  rintro ⟨hi,hj⟩
  apply h
  rw [← hi,← hj]
  rcases κ.property e with hc | hs
  · rw [hc]
    exact Or.inl rfl
  · rw [hs]
    exact Or.inr (Or.inr rfl)

/-- Adding one marked column per bond gives both the full row and the
full column margins. The column condition records its left block label. -/
theorem mem_canonicalSupportedTables_add_pathMarkedCells (κ : OpenPathEdgeAssignment n)
    (r t : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (hB : B ∈ canonicalSupportedTables r t OpenAdjacent) :
    (fun i j ↦ B i j + pathMarkedCells κ i j) ∈ canonicalSupportedTables
      (fun i ↦ r i + kernelOrientationMultiplicity κ i)
      (fun j ↦ t j + if j=Fin.last n then 0 else 1) OpenAdjacent := by
  obtain ⟨hr,hc,hs⟩ := (mem_canonicalSupportedTables r t OpenAdjacent B).mp hB
  apply (mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr
  constructor
  · intro i
    rw [Finset.sum_add_distrib,hr i,sum_pathMarkedCells_row]
  constructor
  · intro j
    rw [Finset.sum_add_distrib,hc j]
    refine Fin.lastCases ?_ (fun e ↦ ?_) j
    · simp [sum_pathMarkedCells_last_col]
    · simp only [sum_pathMarkedCells_castSucc_col,ite_eq_right (pathBond_castSucc_ne_last e)]
  · intro i j hij
    rw [hs i j hij,pathMarkedCells_zero_off_support κ i j hij,add_zero]

theorem sum_pathMarkedCells_col (κ : OpenPathEdgeAssignment n) (j : Fin (n+1)) :
    ∑ i, pathMarkedCells κ i j = if j=Fin.last n then 0 else 1 := by
  refine Fin.lastCases ?_ (fun e ↦ ?_) j
  · simp [sum_pathMarkedCells_last_col]
  · simp only [sum_pathMarkedCells_castSucc_col,ite_eq_right (pathBond_castSucc_ne_last e)]

def pathAddMarks (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ℕ := B i j + pathMarkedCells κ i j

def pathRemoveMarks (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ℕ := B i j - pathMarkedCells κ i j

noncomputable def canonicalMarkedTables (κ : OpenPathEdgeAssignment n) (r t : Fin (n+1) → ℕ) :
    Finset (Fin (n+1) → Fin (n+1) → ℕ) :=
  (canonicalSupportedTables (fun i ↦ r i + kernelOrientationMultiplicity κ i)
    (fun j ↦ t j + if j=Fin.last n then 0 else 1) OpenAdjacent).filter
    (fun B ↦ ∀ i j, pathMarkedCells κ i j ≤ B i j)

theorem mem_canonicalSupportedTables_remove_pathMarkedCells (κ : OpenPathEdgeAssignment n)
    (r t : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ) (hB : B ∈ canonicalMarkedTables κ r t) :
    pathRemoveMarks κ B ∈ canonicalSupportedTables r t OpenAdjacent := by
  obtain ⟨hB,hM⟩ := Finset.mem_filter.mp hB
  obtain ⟨hr,hc,hs⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent B).mp hB
  have he (i j : Fin (n+1)) : pathRemoveMarks κ B i j + pathMarkedCells κ i j = B i j :=
    Nat.sub_add_cancel (hM i j)
  apply (mem_canonicalSupportedTables r t OpenAdjacent _).mpr
  constructor
  · intro i
    have hh := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ he i j)
    rw [Finset.sum_add_distrib, sum_pathMarkedCells_row, hr i] at hh
    exact Nat.add_right_cancel hh
  constructor
  · intro j
    have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ he i j)
    rw [Finset.sum_add_distrib,sum_pathMarkedCells_col,hc j] at hh
    exact Nat.add_right_cancel hh
  · intro i j hij
    rw [pathRemoveMarks,hs i j hij,Nat.zero_sub]

/-- Adding the marked cells is a bijection from the transverse tables to
the full allocation tables that contain the prescribed bond columns. -/
noncomputable def pathMarkedTableEquiv (κ : OpenPathEdgeAssignment n) (r t : Fin (n+1) → ℕ) :
    ↥(canonicalSupportedTables r t OpenAdjacent) ≃ ↥(canonicalMarkedTables κ r t) where
  toFun B := ⟨pathAddMarks κ B.val,Finset.mem_filter.mpr
    ⟨mem_canonicalSupportedTables_add_pathMarkedCells κ r t B.val B.property,
      fun i j ↦ Nat.le_add_left (pathMarkedCells κ i j) (B.val i j)⟩⟩
  invFun B := ⟨pathRemoveMarks κ B.val,mem_canonicalSupportedTables_remove_pathMarkedCells κ r t _ B.property⟩
  left_inv B := by
    apply Subtype.ext
    funext i j
    exact Nat.add_sub_cancel (B.val i j) (pathMarkedCells κ i j)
  right_inv B := by
    apply Subtype.ext
    funext i j
    exact Nat.sub_add_cancel ((Finset.mem_filter.mp B.property).2 i j)

/-- The denominator changes by exactly one occupied cell factor per
marked bond. -/
theorem prod_factorial_pathAddMarks (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) :
    (∏ p : Fin (n+1) × Fin (n+1), (pathAddMarks κ B p.1 p.2).factorial) =
      (∏ p : Fin (n+1) × Fin (n+1), (B p.1 p.2).factorial) *
        ∏ e : Fin n, pathAddMarks κ B (κ.val e) e.castSucc := by
  have hCol (e : Fin n) :
      (∏ i, (pathAddMarks κ B i e.castSucc).factorial) =
        (∏ i, (B i e.castSucc).factorial) * pathAddMarks κ B (κ.val e) e.castSucc := by
    let f (i : Fin (n+1)) := if κ.val e=i then B i e.castSucc + 1 else 1
    have hf : (∏ i, f i) = pathAddMarks κ B (κ.val e) e.castSucc := by
      unfold f
      rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _),pathAddMarks,pathMarkedCells_at_castSucc,ite_eq_left rfl]
    rw [← hf,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : κ.val e=i
    · simp [pathAddMarks,pathMarkedCells_at_castSucc,f,h,Nat.factorial_succ,mul_comm]
    · simp [pathAddMarks,pathMarkedCells_at_castSucc,f,h]
  have hLast : (∏ i, (pathAddMarks κ B i (Fin.last n)).factorial) = ∏ i, (B i (Fin.last n)).factorial := by
    simp [pathAddMarks,pathMarkedCells_at_last]
  simp only [Fintype.prod_prod_type]
  rw [Finset.prod_comm (f := fun i j : Fin (n+1) ↦ (pathAddMarks κ B i j).factorial),
    Finset.prod_comm (f := fun i j : Fin (n+1) ↦ (B i j).factorial),
    Fin.prod_univ_castSucc (fun j ↦ ∏ i, (pathAddMarks κ B i j).factorial),
    Fin.prod_univ_castSucc (fun j ↦ ∏ i, (B i j).factorial),hLast]
  simp_rw [hCol,Finset.prod_mul_distrib]
  ac_rfl

end NHBandPoisson
