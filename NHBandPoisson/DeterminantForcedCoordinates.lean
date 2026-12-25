module

public import NHBandPoisson.DeterminantDiagonalSubset

/-! Expand optional deterministic coordinate means while tracking the
corresponding deletion of row and column labels. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem determinantMoment_add_forcedCoordinates (M : I → Matrix I I ℂ)
    (allowed : Finset I) (c : I → ℂ) :
    determinantMoment (fun i ↦ M i + (if i ∈ allowed then coordinateMoment i (c i) else 0)) =
      ∑ s ∈ allowed.powerset, (∏ i ∈ s, c i) *
        determinantMoment (fun j : {i : I // i ∉ s} ↦ (M j.val).submatrix Subtype.val Subtype.val) := by
  rw [determinantMoment_add_rows, ← Finset.sum_subset (Finset.subset_univ allowed.powerset)]
  · apply Finset.sum_congr rfl
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have he : (fun j ↦ if j ∈ s then (if j ∈ allowed then coordinateMoment j (c j) else 0) else M j) =
        fun j ↦ if j ∈ s then coordinateMoment j (c j) else M j := by
      funext j
      by_cases hj : j ∈ s
      · simp [hj,hsub hj]
      · simp [hj]
    rw [he,determinantMoment_coordinate_subset]
  · intro s _ hs
    have hsub : ¬∀ i ∈ s, i ∈ allowed := fun h ↦ hs (Finset.mem_powerset.mpr h)
    push Not at hsub
    obtain ⟨i,hi,hin⟩ := hsub
    unfold determinantMoment
    apply Finset.sum_eq_zero
    intro σ _
    apply Finset.sum_eq_zero
    intro τ _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hin]),mul_zero]

/-- A mixed determinant with diagonal row moments is the weighted sum
of bijections between its labeled rows and columns. -/
theorem determinantMoment_diagonalRows (m : I → I → ℂ) :
    determinantMoment (fun r ↦ Matrix.diagonal (m r)) = ∑ σ : Equiv.Perm I, ∏ r, m r (σ r) := by
  unfold determinantMoment
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single σ]
  · simp only [Matrix.diagonal_apply_eq]
    have hh : ((Equiv.Perm.sign σ : ℤ) : ℂ) * conj ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hh,one_mul]
  · intro τ _ hne
    have he : ∃ i, σ i ≠ τ i := by
      by_contra! he
      exact hne (Equiv.ext fun i ↦ (he i).symm)
    obtain ⟨i,hi⟩ := he
    have hz : Matrix.diagonal (m i) (σ i) (τ i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
  · simp

end NHBandPoisson
