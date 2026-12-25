module

public import NHBandPoisson.PoissonProduct
public import Mathlib.MeasureTheory.Constructions.Pi

/-! A single box's Laplace loss and the error from multiple hits. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

noncomputable def poissonCellLoss {J : Type*} [Fintype J] (a : J → ℝ) : ℝ :=
  1 - Real.exp (-(∑ j, a j))

noncomputable def poissonCellLinearized {J : Type*} [Fintype J] (a : J → ℝ) : ℝ :=
  ∑ j, (1 - Real.exp (-a j))

noncomputable def poissonCellHitCount {J : Type*} [Fintype J] (a : J → ℝ) : ℝ :=
  ∑ j, if a j = 0 then 0 else 1

noncomputable def poissonCellMultipleHit {J : Type*} [Fintype J] (a : J → ℝ) : ℝ :=
  if 2 ≤ poissonCellHitCount a then poissonCellHitCount a else 0

theorem poissonCellLoss_nonneg {J : Type*} [Fintype J] {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ poissonCellLoss a :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ha j)))

theorem poissonCellLoss_le_one {J : Type*} [Fintype J] (a : J → ℝ) :
    poissonCellLoss a ≤ 1 :=
  sub_le_self _ (Real.exp_nonneg _)

private theorem one_sub_prod_le_sum {J : Type*} (S : Finset J) (u : J → ℝ)
    (h₀ : ∀ i, 0 ≤ u i) (h₁ : ∀ i, u i ≤ 1) :
    1 - (∏ i ∈ S, (1 - u i)) ≤ ∑ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi hT =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    let p := ∏ j ∈ T, (1 - u j)
    have hP : p ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (h₁ j)) (fun j _ ↦ sub_le_self _ (h₀ j))
    change 1 - (1 - u i) * p ≤ _
    calc
      _ = u i + (1 - u i) * (1 - p) := by ring
      _ ≤ u i + 1 * (1 - p) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self _ (h₀ i)) (sub_nonneg.mpr hP)) _
      _ ≤ _ := by rw [one_mul]; exact add_le_add_right hT _

theorem poissonCellLoss_le_linearized {J : Type*} [Fintype J] {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    poissonCellLoss a ≤ poissonCellLinearized a := by
  let u (j : J) := 1 - Real.exp (-a j)
  have h₀ (j : J) : 0 ≤ u j :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha j)))
  have h₁ (j : J) : u j ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  unfold poissonCellLoss poissonCellLinearized
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simpa only [u, sub_sub_cancel] using one_sub_prod_le_sum Finset.univ u h₀ h₁

theorem poissonCellLinearized_le_hitCount {J : Type*} [Fintype J] (a : J → ℝ) :
    poissonCellLinearized a ≤ poissonCellHitCount a := by
  unfold poissonCellLinearized poissonCellHitCount
  apply Finset.sum_le_sum
  intro j _
  by_cases h : a j = 0
  · simp [h]
  · rw [ite_eq_right h]
    exact sub_le_self _ (Real.exp_nonneg _)

private theorem poissonCellLinearized_eq_loss_of_fewer_than_two {J : Type*} [Fintype J]
    (a : J → ℝ) (h : poissonCellHitCount a < 2) :
    poissonCellLinearized a = poissonCellLoss a := by
  classical
  let S := Finset.univ.filter (fun j ↦ a j ≠ 0)
  have hcard : (S.card : ℝ) = poissonCellHitCount a := by
    unfold S poissonCellHitCount
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = 0 <;> simp [hj]
  have hc : S.card ≤ 1 := by
    rw [← hcard] at h
    have h' : S.card < 2 := by exact_mod_cast h
    omega
  have ha (j : J) (hj : j ∉ S) : a j = 0 := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hj
  have hsum : (∑ j ∈ S, a j) = ∑ j, a j :=
    Finset.sum_subset (Finset.subset_univ S) fun j _ ↦ ha j
  have hsum' : (∑ j ∈ S, (1 - Real.exp (-a j))) = ∑ j, (1 - Real.exp (-a j)) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    simp [ha j hj]
  unfold poissonCellLinearized poissonCellLoss
  rw [← hsum, ← hsum']
  by_cases he : S.card = 0
  · rw [Finset.card_eq_zero.mp he]
    simp
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    simp [hj]

/-- The error on a box is bounded by the hit count on the multiple-hit event. -/
theorem poissonCellLinearized_sub_loss_le_multipleHit {J : Type*} [Fintype J]
    {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    poissonCellLinearized a - poissonCellLoss a ≤ poissonCellMultipleHit a := by
  unfold poissonCellMultipleHit
  by_cases h : 2 ≤ poissonCellHitCount a
  · rw [ite_eq_left h]
    exact (sub_le_self _ (poissonCellLoss_nonneg ha)).trans (poissonCellLinearized_le_hitCount a)
  · rw [ite_eq_right h, poissonCellLinearized_eq_loss_of_fewer_than_two a (lt_of_not_ge h), sub_self]

theorem measurable_poissonCellLoss (J : Type*) [Fintype J] :
    Measurable (poissonCellLoss (J := J)) := by
  unfold poissonCellLoss
  fun_prop

theorem measurable_poissonCellLinearized (J : Type*) [Fintype J] :
    Measurable (poissonCellLinearized (J := J)) := by
  unfold poissonCellLinearized
  apply Finset.measurable_fun_sum
  intro j _
  fun_prop

private theorem measurable_poissonCellHitCount (J : Type*) [Fintype J] :
    Measurable (poissonCellHitCount (J := J)) := by
  unfold poissonCellHitCount
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

theorem measurable_poissonCellMultipleHit (J : Type*) [Fintype J] :
    Measurable (poissonCellMultipleHit (J := J)) := by
  unfold poissonCellMultipleHit
  exact Measurable.ite (measurableSet_le measurable_const (measurable_poissonCellHitCount J))
    (measurable_poissonCellHitCount J) measurable_const

theorem poissonCellHitCount_nonneg {J : Type*} [Fintype J] (a : J → ℝ) :
    0 ≤ poissonCellHitCount a :=
  Finset.sum_nonneg fun _ _ ↦ ite_nonneg le_rfl zero_le_one

theorem poissonCellHitCount_le_card {J : Type*} [Fintype J] (a : J → ℝ) :
    poissonCellHitCount a ≤ (Fintype.card J : ℝ) := by
  calc
    _ ≤ ∑ _ : J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> norm_num
    _ = _ := by simp

end NHBandPoisson
