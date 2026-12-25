module

public import PeriodicBands.NormalizedAddedPermanent
public import EllipticLaw.Section4.AlternatingRowKernel

/-! # Nonnegative substochastic noise and shift profiles remain substochastic after the literal normalization -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem normalized_added_profile_apply {ι : Type*} (V D : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    normalizedAddedProfile V D τ i j = (V i j + τ * D i j) / (1 + τ) := by
  unfold normalizedAddedProfile
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem normalized_shift_profile_nonneg {ι : Type*} (V D : Matrix ι ι ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j) {τ : ℝ} (hτ : 0 ≤ τ) (i j : ι) :
    0 ≤ normalizedAddedProfile V D τ i j := by
  rw [normalized_added_profile_apply]
  exact div_nonneg (add_nonneg (hV i j) (mul_nonneg hτ (hD i j))) (by linarith)

theorem normalized_shift_profile_row_bound {ι : Type*} [Fintype ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i, (∑ j, V i j) ≤ 1) (hD : ∀ i, (∑ j, D i j) ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (i : ι) : (∑ j, normalizedAddedProfile V D τ i j) ≤ 1 := by
  simp_rw [normalized_added_profile_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (div_le_one (by linarith : 0 < 1 + τ)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (hD i) hτ, hV i]

theorem normalized_shift_profile_column_bound {ι : Type*} [Fintype ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ j, (∑ i, V i j) ≤ 1) (hD : ∀ j, (∑ i, D i j) ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (j : ι) : (∑ i, normalizedAddedProfile V D τ i j) ≤ 1 := by
  simp_rw [normalized_added_profile_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (div_le_one (by linarith : 0 < 1 + τ)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (hD j) hτ, hV j]

end PeriodicBands
