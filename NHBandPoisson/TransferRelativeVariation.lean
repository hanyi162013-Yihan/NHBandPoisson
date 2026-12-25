module

public import NHBandPoisson.KernelTransferBoundary

/-! Relative entrywise derivative bounds compose over adjacent products. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem transferProduct_append (l r : List (TransferFactor I)) :
    transferProduct (l ++ r) = transferProduct l * transferProduct r := by
  simp [transferProduct,List.prod_append]

theorem transferProductVariation_append (l r : List (TransferFactor I)) :
    transferProductVariation (l ++ r) =
      transferProductVariation l * transferProduct r + transferProduct l * transferProductVariation r := by
  induction l with
  | nil => simp [transferProduct,transferProductVariation]
  | cons a l ih =>
    rw [List.cons_append,transferProductVariation,transferProductVariation,transferProduct_cons,
      transferProduct_append,ih]
    noncomm_ring

theorem transferProductVariation_singleton (a : TransferFactor I) :
    transferProductVariation [a] = a.derivative := by
  simp [transferProduct,transferProductVariation]

theorem transferProduct_singleton (a : TransferFactor I) :
    transferProduct [a] = a.matrix := by simp [transferProduct]

theorem abs_transferProductVariation_append_le (l r : List (TransferFactor I)) (a b : ℝ)
    (hl : ∀ s ∈ l, ∀ i j, 0 ≤ s.matrix i j) (hr : ∀ s ∈ r, ∀ i j, 0 ≤ s.matrix i j)
    (hda : ∀ i j, |transferProductVariation l i j| ≤ a * transferProduct l i j)
    (hdb : ∀ i j, |transferProductVariation r i j| ≤ b * transferProduct r i j)
    (i j : I) : |transferProductVariation (l ++ r) i j| ≤ (a+b)*transferProduct (l ++ r) i j := by
  have Hl p q : |transferProduct l p q| ≤ 1*transferProduct l p q := by
    rw [abs_of_nonneg (transferProduct_apply_nonneg l hl p q),one_mul]
  have Hr p q : |transferProduct r p q| ≤ 1*transferProduct r p q := by
    rw [abs_of_nonneg (transferProduct_apply_nonneg r hr p q),one_mul]
  rw [transferProductVariation_append,transferProduct_append,Matrix.add_apply]
  refine (abs_add_le ..).trans ?_
  have h₁ := abs_transferProduct_mul_apply_le _ _ _ _ a 1 hda Hr i j
  have h₂ := abs_transferProduct_mul_apply_le _ _ _ _ 1 b Hl hdb i j
  simpa only [mul_one,one_mul,add_mul] using add_le_add h₁ h₂

private theorem transferProduct_row_compare (l : List (TransferFactor I)) (hl : l ≠ []) (c : ℝ)
    (h : ∀ s ∈ l, ∀ i j, 0 ≤ s.matrix i j)
    (hrow : ∀ s ∈ l, ∀ i j k, s.matrix k j ≤ c*s.matrix i j)
    (i j k : I) : transferProduct l k j ≤ c*transferProduct l i j := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [transferProduct_cons,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hrow a (by simp) i p k)
    (transferProduct_apply_nonneg r (fun s hs ↦ h s (List.mem_cons_of_mem _ hs)) p j)

private theorem transferProduct_col_compare (l : List (TransferFactor I)) (hl : l ≠ []) (c : ℝ)
    (h : ∀ s ∈ l, ∀ i j, 0 ≤ s.matrix i j)
    (hcol : ∀ s ∈ l, ∀ i j k, s.matrix i k ≤ c*s.matrix i j)
    (i j k : I) : transferProduct l i k ≤ c*transferProduct l i j := by
  let r := l.dropLast
  let a := l.getLast hl
  have he : r ++ [a]=l := List.dropLast_append_getLast hl
  have hmem (s : TransferFactor I) (hs : s ∈ r ++ [a]) : s ∈ l := he ▸ hs
  rw [← he,transferProduct_append,transferProduct_singleton,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hcol a (hmem a (by simp)) p j k)
    (transferProduct_apply_nonneg r (fun s hs ↦ h s (hmem s (List.mem_append_left _ hs))) i p)

/-- For a run of good factors, only one bounded commutator remains after
summing all first-order product errors. -/
theorem abs_transferGoodRunVariation_le (K : Matrix I I ℝ) (l : List (TransferFactor I))
    (c d ε : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hk : ∀ i j, |K i j|≤d)
    (h : ∀ s ∈ l, ∀ i j, 0 ≤ s.matrix i j)
    (hrow : ∀ s ∈ l, ∀ i j k, s.matrix k j ≤ c*s.matrix i j)
    (hcol : ∀ s ∈ l, ∀ i j k, s.matrix i k ≤ c*s.matrix i j)
    (he : ∀ s ∈ l, s.relativeError = ε)
    (herror : ∀ s ∈ l, ∀ i j,
      |(s.derivative-transferCommutator K s.matrix) i j| ≤ s.relativeError*s.matrix i j)
    (i j : I) : |transferProductVariation l i j| ≤
      (ε*l.length+2*(Fintype.card I : ℝ)*d*c)*transferProduct l i j := by
  by_cases hl : l = []
  · subst l
    have hp := transferProduct_apply_nonneg ([] : List (TransferFactor I)) (by simp) i j
    simpa [transferProductVariation] using
      (mul_nonneg (show 0 ≤ 2*(Fintype.card I : ℝ)*d*c by positivity) hp)
  have hsum : (l.map TransferFactor.relativeError).sum = ε*l.length := by
    have hm : l.map TransferFactor.relativeError = l.map (fun _ ↦ ε) :=
      List.map_congr_left he
    rw [hm,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm]
  have hA := abs_transferProductVariation_sub_commutator_le K l h herror i j
  rw [hsum] at hA
  have hB := abs_transferCommutator_le K (transferProduct l) c d (transferProduct_apply_nonneg l h) hk
    (transferProduct_row_compare l hl c h hrow) (transferProduct_col_compare l hl c h hcol) i j
  let D := transferProductVariation l i j
  let C := transferCommutator K (transferProduct l) i j
  have hRewrite : D = (D-C)+C := by ring
  calc
    |D| = |(D-C)+C| := congrArg abs hRewrite
    _ ≤ |D-C|+|C| := abs_add_le ..
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hA hB

end NHBandPoisson
