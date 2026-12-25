module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Ring.GeomSum

/-! # Uniform finite geometric-product bounds for greedy row selection

Only elementary finite products are used. These are the deterministic
moment-budget factors for the deficit process in Lemma C.7.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem shifted_finite_geometric_sum_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, p ^ (j + 1)) ≤ p / (1 - p) := by
  have hGeom := geom_sum_mul_neg p n
  have hBase : (∑ j ∈ Finset.range n, p ^ j) ≤ 1 / (1 - p) := by
    apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
    nlinarith [pow_nonneg hp0 n]
  have hShift : (∑ j ∈ Finset.range n, p ^ (j + 1)) = p * ∑ j ∈ Finset.range n, p ^ j := by
    simp only [pow_succ', Finset.mul_sum]
  rw [hShift]
  have h := mul_le_mul_of_nonneg_left hBase hp0
  simpa only [mul_one_div] using h

theorem geometric_step_parameter_bounds {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (j : ℕ) :
    0 ≤ t * p ^ (j + 1) ∧ t * p ^ (j + 1) ≤ t * p ∧ 0 < 1 - t * p ^ (j + 1) := by
  have hPow : p ^ j ≤ 1 := pow_le_one₀ hp0 hp1.le
  have hNext : p ^ (j + 1) ≤ p := by
    rw [pow_succ]
    nlinarith [pow_nonneg hp0 j]
  have hScale := mul_le_mul_of_nonneg_left hNext ht
  exact ⟨by positivity, hScale, by linarith⟩

theorem inverse_one_sub_geometric_le_exp {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (j : ℕ) :
    (1 - t * p ^ (j + 1))⁻¹ ≤ Real.exp ((t / (1 - t * p)) * p ^ (j + 1)) := by
  have hBounds := geometric_step_parameter_bounds hp0 hp1 ht htp j
  have hDen : 0 < 1 - t * p := sub_pos.mpr htp
  have hInv : (1 - t * p ^ (j + 1))⁻¹ ≤ 1 + (t * p ^ (j + 1)) / (1 - t * p) := by
    have hRecip := one_div_le_one_div_of_le hDen (show 1 - t * p ≤ 1 - t * p ^ (j + 1) by linarith [hBounds.2.1])
    have hScaled := mul_le_mul_of_nonneg_left hRecip hBounds.1
    have hIdentity : (1 - t * p ^ (j + 1))⁻¹ = 1 + (t * p ^ (j + 1)) / (1 - t * p ^ (j + 1)) := by
      field_simp [hBounds.2.2.ne']
      <;> ring
    rw [hIdentity]
    simpa only [div_eq_mul_inv, one_div, one_mul, add_comm] using add_le_add_left hScaled 1
  have hExp := Real.add_one_le_exp ((t / (1 - t * p)) * p ^ (j + 1))
  apply hInv.trans
  convert hExp using 1 <;> ring

theorem finite_greedy_rejection_product_bound {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 - t * p ^ (j + 1))⁻¹) ≤
      Real.exp ((t / (1 - t * p)) * (p / (1 - p))) := by
  calc
    _ ≤ ∏ j ∈ Finset.range n, Real.exp ((t / (1 - t * p)) * p ^ (j + 1)) := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact inv_nonneg.mpr (geometric_step_parameter_bounds hp0 hp1 ht htp j).2.2.le
      · intro j _
        exact inverse_one_sub_geometric_le_exp hp0 hp1 ht htp j
    _ = Real.exp ((t / (1 - t * p)) * ∑ j ∈ Finset.range n, p ^ (j + 1)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (shifted_finite_geometric_sum_bound hp0 hp1 n) (by positivity))

end PeriodicBands
