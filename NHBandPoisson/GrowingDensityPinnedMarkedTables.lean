module

public import NHBandPoisson.GrowingDensityPinnedTableFactors
public import NHBandPoisson.KernelTableCoefficients

/-! Mark the outward columns in an allocation table while preserving
the actual open-path support and the equal margins at an arbitrary pin. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

theorem growingDensityPinnedColumnOwner_eq_succAbove (r : Fin (n+1)) (e : Fin n) :
    growingDensityPinnedColumnOwner r e = r.succAbove e := by
  by_cases h : e.val < r.val
  · rw [growingDensityPinnedColumnOwner, ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h]
  · rw [growingDensityPinnedColumnOwner, ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]

def growingDensityPinnedColumnEquiv (r : Fin (n+1)) : Fin (n+1) ≃ Fin (n+1) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' r).symm

@[simp] theorem growingDensityPinnedColumnEquiv_last (r : Fin (n+1)) :
    growingDensityPinnedColumnEquiv r (Fin.last n) = r := by
  simp [growingDensityPinnedColumnEquiv]

@[simp] theorem growingDensityPinnedColumnEquiv_castSucc (r : Fin (n+1)) (e : Fin n) :
    growingDensityPinnedColumnEquiv r e.castSucc = growingDensityPinnedColumnOwner r e := by
  rw [growingDensityPinnedColumnOwner_eq_succAbove]
  simp [growingDensityPinnedColumnEquiv, finSuccEquiv'_below (Fin.castSucc_lt_last e)]

def growingDensityPinnedMarkedCells (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (i j : Fin (n+1)) : ℕ :=
  pathMarkedCells κ i ((growingDensityPinnedColumnEquiv r).symm j)

theorem growingDensityPinnedMarkedCells_at_owner (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) (e : Fin n) :
    growingDensityPinnedMarkedCells r κ i (growingDensityPinnedColumnOwner r e) =
      if κ.val e=i then 1 else 0 := by
  unfold growingDensityPinnedMarkedCells
  rw [← growingDensityPinnedColumnEquiv_castSucc, Equiv.symm_apply_apply, pathMarkedCells_at_castSucc]

theorem growingDensityPinnedMarkedCells_at_pin (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) : growingDensityPinnedMarkedCells r κ i r = 0 := by
  unfold growingDensityPinnedMarkedCells
  have h : (growingDensityPinnedColumnEquiv r).symm r = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr (growingDensityPinnedColumnEquiv_last r).symm
  rw [h, pathMarkedCells_at_last]

theorem sum_growingDensityPinnedMarkedCells_row (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) : ∑ j, growingDensityPinnedMarkedCells r κ i j = kernelOrientationMultiplicity κ i := by
  unfold growingDensityPinnedMarkedCells
  rw [Equiv.sum_comp, sum_pathMarkedCells_row]

theorem sum_growingDensityPinnedMarkedCells_col (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (j : Fin (n+1)) : (∑ i, growingDensityPinnedMarkedCells r κ i j) = if j=r then 0 else 1 := by
  by_cases hj : j=r
  · subst j
    simp [growingDensityPinnedMarkedCells_at_pin]
  · obtain ⟨e, he⟩ := exists_growingDensityPinnedColumnOwner r j hj
    rw [ite_eq_right hj, ← he]
    simp only [growingDensityPinnedMarkedCells_at_owner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem growingDensityPinnedMarkedCells_zero_off_support (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (i j : Fin (n+1)) (h : ¬ OpenAdjacent i j) : growingDensityPinnedMarkedCells r κ i j=0 := by
  by_cases hj : j=r
  · subst j
    exact growingDensityPinnedMarkedCells_at_pin r κ i
  · obtain ⟨e, he⟩ := exists_growingDensityPinnedColumnOwner r j hj
    rw [← he, growingDensityPinnedMarkedCells_at_owner, ite_eq_right]
    intro hi
    apply h
    rw [← he, ← hi]
    rcases κ.property e with ha|ha <;> rcases growingDensityPinnedColumnOwner_incident r e with hb|hb
    · rw [ha,hb]; exact Or.inl rfl
    · rw [ha,hb]; exact Or.inr (Or.inl rfl)
    · rw [ha,hb]; exact Or.inr (Or.inr rfl)
    · rw [ha,hb]; exact Or.inl rfl

def growingDensityPinnedAddMarks (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (i j : Fin (n+1)) : ℕ :=
  B i j+growingDensityPinnedMarkedCells r κ i j

def growingDensityPinnedRemoveMarks (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (i j : Fin (n+1)) : ℕ :=
  B i j-growingDensityPinnedMarkedCells r κ i j

def growingDensityPinnedMarkedTables (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (s t : Fin (n+1) → ℕ) : Finset (Fin (n+1) → Fin (n+1) → ℕ) :=
  (canonicalSupportedTables (fun i ↦ s i+kernelOrientationMultiplicity κ i)
    (fun j ↦ t j+if j=r then 0 else 1) OpenAdjacent).filter
      (fun B ↦ ∀ i j, growingDensityPinnedMarkedCells r κ i j ≤ B i j)

theorem mem_growingDensityPinnedMarkedTables_add (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (s t : Fin (n+1) → ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (hB : B ∈ canonicalSupportedTables s t OpenAdjacent) :
    growingDensityPinnedAddMarks r κ B ∈ growingDensityPinnedMarkedTables r κ s t := by
  obtain ⟨hr,hc,hs⟩ := (mem_canonicalSupportedTables s t OpenAdjacent B).mp hB
  apply Finset.mem_filter.mpr
  refine ⟨(mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr ⟨?_,?_,?_⟩,
    fun i j ↦ Nat.le_add_left _ _⟩
  · intro i
    simp only [growingDensityPinnedAddMarks, Finset.sum_add_distrib, hr i,
      sum_growingDensityPinnedMarkedCells_row]
  · intro j
    simp only [growingDensityPinnedAddMarks, Finset.sum_add_distrib, hc j,
      sum_growingDensityPinnedMarkedCells_col]
  · intro i j hij
    simp [growingDensityPinnedAddMarks, hs i j hij, growingDensityPinnedMarkedCells_zero_off_support r κ i j hij]

theorem mem_growingDensityPinnedMarkedTables_remove (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (s t : Fin (n+1) → ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (hB : B ∈ growingDensityPinnedMarkedTables r κ s t) :
    growingDensityPinnedRemoveMarks r κ B ∈ canonicalSupportedTables s t OpenAdjacent := by
  obtain ⟨hB,hM⟩ := Finset.mem_filter.mp hB
  obtain ⟨hr,hc,hs⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent B).mp hB
  have he (i j : Fin (n+1)) : growingDensityPinnedRemoveMarks r κ B i j+
      growingDensityPinnedMarkedCells r κ i j = B i j := Nat.sub_add_cancel (hM i j)
  apply (mem_canonicalSupportedTables s t OpenAdjacent _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    have hh := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ he i j)
    rw [Finset.sum_add_distrib, sum_growingDensityPinnedMarkedCells_row, hr i] at hh
    exact Nat.add_right_cancel hh
  · intro j
    have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ he i j)
    rw [Finset.sum_add_distrib, sum_growingDensityPinnedMarkedCells_col, hc j] at hh
    exact Nat.add_right_cancel hh
  · intro i j hij
    rw [growingDensityPinnedRemoveMarks,hs i j hij,Nat.zero_sub]

/-- Adding the outward marked columns is a bijection onto the full
supported tables that contain those cells. -/
def growingDensityPinnedMarkedTableEquiv (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n)
    (s t : Fin (n+1) → ℕ) :
    ↥(canonicalSupportedTables s t OpenAdjacent) ≃ ↥(growingDensityPinnedMarkedTables r κ s t) where
  toFun B := ⟨growingDensityPinnedAddMarks r κ B.val, mem_growingDensityPinnedMarkedTables_add r κ s t _ B.property⟩
  invFun B := ⟨growingDensityPinnedRemoveMarks r κ B.val, mem_growingDensityPinnedMarkedTables_remove r κ s t _ B.property⟩
  left_inv B := by
    apply Subtype.ext
    funext i j
    exact Nat.add_sub_cancel (B.val i j) (growingDensityPinnedMarkedCells r κ i j)
  right_inv B := by
    apply Subtype.ext
    funext i j
    exact Nat.sub_add_cancel ((Finset.mem_filter.mp B.property).2 i j)

end NHBandPoisson
