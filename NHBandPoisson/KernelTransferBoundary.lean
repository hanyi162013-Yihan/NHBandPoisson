module

public import NHBandPoisson.KernelTransferProduct
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The product variation and boundary comparison for good transfer runs. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem hasDerivAt_transferMul_entry (A B : ℝ → Matrix I I ℝ)
    (DA DB : Matrix I I ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun u ↦ A u i j) (DA i j) t)
    (hB : ∀ i j, HasDerivAt (fun u ↦ B u i j) (DB i j) t) (i j : I) :
    HasDerivAt (fun u ↦ (A u * B u) i j) ((DA * B t + A t * DB) i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hA i k).fun_mul (hB k j))

/-- The algebraic product variation is the entrywise derivative of the
ordered product of transfer matrices. -/
theorem hasDerivAt_transferProduct_entry (t : ℝ)
    (rows : List ((ℝ → Matrix I I ℝ) × Matrix I I ℝ))
    (h : ∀ r ∈ rows, ∀ i j, HasDerivAt (fun u ↦ r.1 u i j) (r.2 i j) t) (i j : I) :
    HasDerivAt (fun u : ℝ ↦
      (rows.map (fun r : (ℝ → Matrix I I ℝ) × Matrix I I ℝ ↦ r.1 u)).prod i j)
      (transferProductVariation (rows.map (fun r ↦ ⟨r.1 t,r.2,0⟩)) i j) t := by
  induction rows generalizing i j with
  | nil => exact hasDerivAt_const _ _
  | cons r rows ih =>
    have hr := h r (by simp)
    have ht := ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs))
    let A (u : ℝ) := (rows.map (fun s ↦ s.1 u)).prod
    let DA := transferProductVariation (rows.map (fun s ↦ ⟨s.1 t,s.2,0⟩))
    have hProd := hasDerivAt_transferMul_entry r.1 A r.2 DA t hr ht i j
    simpa only [List.map_cons, List.prod_cons, transferProductVariation, transferProduct,
      List.map_map, Function.comp_def] using hProd

omit [DecidableEq I] in
private theorem transfer_nonneg_mul (A B : Matrix I I ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j) (i j : I) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha i k) (hb k j)

omit [DecidableEq I] in
/-- Row and column comparisons survive multiplication by other nonnegative
factors. The first and last factors control the two boundary comparisons. -/
theorem transferProduct_boundary_compare (A M B : Matrix I I ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hm : ∀ i j, 0 ≤ M i j) (hb : ∀ i j, 0 ≤ B i j)
    (c : ℝ) (hrow : ∀ i j k, A k j ≤ c * A i j)
    (hcol : ∀ i j k, B i k ≤ c * B i j) (i j k : I) :
    (A * M * B) k j ≤ c * (A * M * B) i j ∧
      (A * M * B) i k ≤ c * (A * M * B) i j := by
  constructor
  · rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrow i l k) (transfer_nonneg_mul M B hm hb l j)
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hcol l j k) (transfer_nonneg_mul A M ha hm i l)

omit [DecidableEq I] in
/-- A bounded generator has a bounded commutator relative to a nonnegative
matrix whose rows and columns can be compared entrywise. -/
theorem abs_transferCommutator_le (K M : Matrix I I ℝ) (c d : ℝ)
    (hm : ∀ i j, 0 ≤ M i j) (hk : ∀ i j, |K i j| ≤ d)
    (hr : ∀ i j k, M k j ≤ c * M i j) (hc : ∀ i j k, M i k ≤ c * M i j)
    (i j : I) :
    |transferCommutator K M i j| ≤ (2 * (Fintype.card I : ℝ) * d * c) * M i j := by
  have bound {x y : ℝ} (hx : |x| ≤ d) (hy : 0 ≤ y) (hy' : y ≤ c * M i j) :
      |x * y| ≤ d * (c * M i j) := by
    rw [abs_mul, abs_of_nonneg hy]
    exact mul_le_mul hx hy' hy ((abs_nonneg x).trans hx)
  have hL : |(K * M) i j| ≤ (Fintype.card I : ℝ) * (d * (c * M i j)) := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, |K i k * M k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : I, d * (c * M i j) :=
        Finset.sum_le_sum fun k _ ↦ bound (hk i k) (hm k j) (hr i j k)
      _ = _ := by simp
  have hR : |(M * K) i j| ≤ (Fintype.card I : ℝ) * (d * (c * M i j)) := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, |M i k * K k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : I, d * (c * M i j) := by
        apply Finset.sum_le_sum
        intro k _
        rw [mul_comm]
        exact bound (hk k j) (hm i k) (hc i j k)
      _ = _ := by simp
  change |(K*M) i j - (M*K) i j| ≤ _
  refine (abs_sub _ _).trans ((add_le_add hL hR).trans ?_)
  exact le_of_eq (by ring)

end NHBandPoisson
