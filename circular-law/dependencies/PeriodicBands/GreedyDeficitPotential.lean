module

public import PeriodicBands.GreedyRejectionBudget

/-! # A finite deficit potential for the greedy row-selection argument

The potential vanishes at full rank. At positive deficit, a rejection
probability bounded by p^r contracts its expected value by 1/t.
The uniform product budget bounds the initial potential independently of k.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def greedyDeficitMajorant (p t : ℝ) (r : ℕ) : ℝ :=
  t ^ r * ∏ j ∈ Finset.range r, (1 - t * p ^ (j + 1))⁻¹

def greedyDeficitPotential (p t : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else greedyDeficitMajorant p t r

theorem greedyDeficitMajorant_succ (p t : ℝ) (r : ℕ) :
    greedyDeficitMajorant p t (r + 1) = t * greedyDeficitMajorant p t r * (1 - t * p ^ (r + 1))⁻¹ := by
  simp only [greedyDeficitMajorant, pow_succ, Finset.prod_range_succ]
  ring

theorem greedyDeficitMajorant_nonneg {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (r : ℕ) : 0 ≤ greedyDeficitMajorant p t r := by
  apply mul_nonneg (pow_nonneg ht r)
  apply Finset.prod_nonneg
  intro j _
  exact inv_nonneg.mpr (geometric_step_parameter_bounds hp0 hp1 ht htp j).2.2.le

theorem greedyDeficitMajorant_lower_bound {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 1 ≤ t) (htp : t * p < 1) (r : ℕ) : 1 ≤ greedyDeficitMajorant p t r := by
  have ht0 := zero_le_one.trans ht
  have hProd : 1 ≤ ∏ j ∈ Finset.range r, (1 - t * p ^ (j + 1))⁻¹ := by
    apply Finset.one_le_prod₀
    intro j _
    have hBounds := geometric_step_parameter_bounds hp0 hp1 ht0 htp j
    exact (one_le_inv₀ hBounds.2.2).mpr (by linarith [hBounds.1])
  have hPow : 1 ≤ t ^ r := one_le_pow₀ ht
  exact one_le_mul_of_one_le_of_one_le hPow hProd

theorem greedyDeficitMajorant_upper_bound {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (r : ℕ) :
    greedyDeficitMajorant p t r ≤ Real.exp ((t / (1 - t * p)) * (p / (1 - p))) * t ^ r := by
  have h := mul_le_mul_of_nonneg_left (finite_greedy_rejection_product_bound hp0 hp1 ht htp r) (pow_nonneg ht r)
  simpa only [greedyDeficitMajorant, mul_comm] using h

theorem greedyDeficitMajorant_step_identity {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 < t) (htp : t * p < 1) (r : ℕ) :
    p ^ (r + 1) * greedyDeficitMajorant p t (r + 1) + greedyDeficitMajorant p t r =
      greedyDeficitMajorant p t (r + 1) / t := by
  have hDen := (geometric_step_parameter_bounds hp0 hp1 ht.le htp r).2.2.ne'
  have hRec : greedyDeficitMajorant p t (r + 1) * (1 - t * p ^ (r + 1)) = t * greedyDeficitMajorant p t r := by
    rw [greedyDeficitMajorant_succ]
    simp only [mul_assoc, inv_mul_cancel₀ hDen, mul_one]
  apply (eq_div_iff ht.ne').mpr
  nlinarith [hRec]

theorem greedyDeficitPotential_bounds {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 ≤ t) (htp : t * p < 1) (r : ℕ) :
    0 ≤ greedyDeficitPotential p t r ∧ greedyDeficitPotential p t r ≤ greedyDeficitMajorant p t r := by
  have h := greedyDeficitMajorant_nonneg hp0 hp1 ht htp r
  by_cases hr : r = 0
  · subst r
    simp [greedyDeficitPotential, greedyDeficitMajorant]
  · simp [greedyDeficitPotential, hr, h]

theorem greedyDeficitPotential_one_step {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ht : 0 < t) (htp : t * p < 1) (r : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ p ^ (r + 1)) :
    a * greedyDeficitPotential p t (r + 1) + (1 - a) * greedyDeficitPotential p t r ≤
      (1 / t) * greedyDeficitPotential p t (r + 1) := by
  have hSucc : greedyDeficitPotential p t (r + 1) = greedyDeficitMajorant p t (r + 1) := by
    simp only [greedyDeficitPotential, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
  have hBounds := greedyDeficitPotential_bounds hp0 hp1 ht.le htp r
  have hNext := greedyDeficitMajorant_nonneg hp0 hp1 ht.le htp (r + 1)
  have hFirst := mul_le_mul_of_nonneg_right ha hNext
  have hSecond : (1 - a) * greedyDeficitPotential p t r ≤ greedyDeficitMajorant p t r := by
    have h := mul_le_mul_of_nonneg_right (show 1 - a ≤ 1 by linarith) hBounds.1
    exact (h.trans_eq (one_mul _)).trans hBounds.2
  rw [hSucc]
  calc
    _ ≤ p ^ (r + 1) * greedyDeficitMajorant p t (r + 1) + greedyDeficitMajorant p t r := add_le_add hFirst hSecond
    _ = _ := by rw [greedyDeficitMajorant_step_identity hp0 hp1 ht htp r]; ring

end PeriodicBands
