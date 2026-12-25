module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The product estimate used for the Laplace functional of independent boxes. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

private theorem exp_neg_sub_bernoulli_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have he : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    apply inv_anti₀ hpos
    linarith [Real.add_one_le_exp x]
  calc
    _ ≤ (1 + x)⁻¹ - (1 - x) := sub_le_sub_right he _
    _ = x ^ 2 / (1 + x) := by
      rw [inv_eq_one_div, sub_eq_iff_eq_add]
      field_simp
      ring
    _ ≤ x ^ 2 := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_nonneg (sq_nonneg x) hx]

private theorem exp_neg_product_difference_le {I : Type*}
    (s : Finset I) (a : I → ℝ) (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ 1) :
    Real.exp (-(∑ i ∈ s, a i)) - (∏ i ∈ s, (1 - a i)) ≤ ∑ i ∈ s, a i ^ 2 := by
  classical
  have hp (t : Finset I) : 0 ≤ ∏ i ∈ t, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (h₁ i)
  have hp₁ (t : Finset I) : (∏ i ∈ t, (1 - a i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (h₁ i)) (fun i _ ↦ sub_le_self _ (h₀ i))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ht =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, neg_add, Real.exp_add]
    let p := ∏ j ∈ t, (1 - a j)
    let b := ∑ j ∈ t, a j
    change Real.exp (-a i) * Real.exp (-b) - (1 - a i) * p ≤ a i ^ 2 + ∑ j ∈ t, a j ^ 2
    calc
      _ = Real.exp (-a i) * (Real.exp (-b) - p) + (Real.exp (-a i) - (1 - a i)) * p := by ring
      _ ≤ Real.exp (-a i) * (∑ j ∈ t, a j ^ 2) + a i ^ 2 * p :=
        add_le_add (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_right (exp_neg_sub_bernoulli_le (h₀ i)) (hp t))
      _ ≤ 1 * (∑ j ∈ t, a j ^ 2) + a i ^ 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ i)))
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) (mul_le_mul_of_nonneg_left (hp₁ t) (sq_nonneg _))
      _ = _ := by ring

private theorem bernoulli_product_le_exp_neg_sum {I : Type*}
    (s : Finset I) (a : I → ℝ) (h₁ : ∀ i, a i ≤ 1) :
    (∏ i ∈ s, (1 - a i)) ≤ Real.exp (-(∑ i ∈ s, a i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (h₁ i))
    (fun i _ ↦ Real.one_sub_le_exp_neg (a i))

private theorem exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have h := Real.one_sub_le_exp_neg (b - a)
  calc
    _ = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-a) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (sub_nonneg.mpr hab)
    _ = _ := one_mul _

theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact exp_neg_sub_exp_neg_le ha hab
  · rw [abs_sub_comm (Real.exp (-a)) (Real.exp (-b)), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact exp_neg_sub_exp_neg_le hb hba

/-- Quantitative comparison of a product of rare-event survival probabilities
with the exponential of a candidate total intensity. -/
theorem poisson_survival_product_error {I : Type*} (s : Finset I) (a : I → ℝ)
    (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    |(∏ i ∈ s, (1 - a i)) - Real.exp (-Λ)| ≤
      (∑ i ∈ s, a i ^ 2) + |(∑ i ∈ s, a i) - Λ| := by
  let p := ∏ i ∈ s, (1 - a i)
  let q := Real.exp (-(∑ i ∈ s, a i))
  have hpq : p ≤ q := bernoulli_product_le_exp_neg_sum s a h₁
  change |p - Real.exp (-Λ)| ≤ _
  calc
    _ ≤ |p - q| + |q - Real.exp (-Λ)| := by
      rw [show p - Real.exp (-Λ) = (p - q) + (q - Real.exp (-Λ)) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
      exact add_le_add (exp_neg_product_difference_le s a h₀ h₁)
        (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun i _ ↦ h₀ i) hΛ)

end NHBandPoisson
