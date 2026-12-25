module

public import PeriodicBands.NormalizedAddedPermanent

/-! # Equality of injective row and column labels gives the literal nonnegative partial-permutation shift mask -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

def matchingVarianceMask {ι α : Type*} [DecidableEq α] (rows cols : ι → α) : Matrix ι ι ℝ :=
  fun i j => if rows i = cols j then 1 else 0

theorem matching_variance_mask_nonneg {ι α : Type*} [DecidableEq α] (rows cols : ι → α) (i j : ι) :
    0 ≤ matchingVarianceMask rows cols i j := by unfold matchingVarianceMask; split_ifs <;> norm_num

theorem matching_variance_mask_row_sum {ι α : Type*} [Fintype ι] [DecidableEq α]
    (rows cols : ι → α) (hCols : Function.Injective cols) (i : ι) :
    (∑ j, matchingVarianceMask rows cols i j) ≤ 1 := by
  classical
  by_cases h : ∃ j, rows i = cols j
  · obtain ⟨j, hj⟩ := h
    have hAt (k : ι) : matchingVarianceMask rows cols i k = if j = k then 1 else 0 := by
      simp only [matchingVarianceMask, hj, hCols.eq_iff]
    simp_rw [hAt]
    simp
  · have hAt (j : ι) : matchingVarianceMask rows cols i j = 0 := by
      exact if_neg (fun hj => h ⟨j, hj⟩)
    simp_rw [hAt]
    simp

theorem matching_variance_mask_column_sum {ι α : Type*} [Fintype ι] [DecidableEq α]
    (rows cols : ι → α) (hRows : Function.Injective rows) (j : ι) :
    (∑ i, matchingVarianceMask rows cols i j) ≤ 1 := by
  have h := matching_variance_mask_row_sum cols rows hRows j
  simpa only [matchingVarianceMask, eq_comm] using h

theorem matching_variance_mask_distinct_row_product {ι α : Type*} [DecidableEq α]
    (rows cols : ι → α) (hRows : Function.Injective rows) {i j : ι} (hij : i ≠ j) (a : ι) :
    matchingVarianceMask rows cols i a * matchingVarianceMask rows cols j a = 0 := by
  unfold matchingVarianceMask
  by_cases hi : rows i = cols a
  · have hj : rows j ≠ cols a := fun hj => hij (hRows (hi.trans hj.symm))
    simp [hi, hj]
  · simp [hi]

theorem matching_variance_mask_distinct_row_gram {ι α : Type*} [Fintype ι] [DecidableEq α]
    (rows cols : ι → α) (hRows : Function.Injective rows) {i j : ι} (hij : i ≠ j) :
    (∑ a, matchingVarianceMask rows cols i a * matchingVarianceMask rows cols j a) = 0 := by
  simp_rw [matching_variance_mask_distinct_row_product rows cols hRows hij, Finset.sum_const_zero]

end PeriodicBands
