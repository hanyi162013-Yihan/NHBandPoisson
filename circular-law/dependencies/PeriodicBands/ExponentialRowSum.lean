module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! # A uniform elementary upper bound for exponentially tilted row sums -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_exponential_sum_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.exp (-x * k)) ≤ Real.exp x / x := by
  let q := Real.exp (-x)
  let S := ∑ k ∈ Finset.range n, q ^ k
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hPower (k : ℕ) : Real.exp (-x * k) = q ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hPower]
  change S ≤ Real.exp x / x
  have hGeom : S * (1 - q) ≤ 1 := by
    dsimp only [S]
    rw [geom_sum_mul_neg]
    have hq : 0 ≤ q ^ n := by positivity
    linarith
  have hExp : Real.exp x * (1 - q) = Real.exp x - 1 := by
    rw [mul_sub, mul_one]
    dsimp only [q]
    rw [← Real.exp_add]
    simp
  apply (le_div_iff₀ hx).mpr
  calc
    S * x ≤ S * (Real.exp x - 1) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hS
    _ = Real.exp x * (S * (1 - q)) := by rw [← hExp]; ring
    _ ≤ Real.exp x * 1 := mul_le_mul_of_nonneg_left hGeom (Real.exp_pos _).le
    _ = _ := mul_one _

theorem finite_exponential_average_bound {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 0 < b) :
    (b : ℝ)⁻¹ * (∑ k : Fin b, Real.exp (-a * k.val / b)) ≤ Real.exp (a / b) / a := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h := finite_exponential_sum_bound (div_pos ha hbR) b
  have hTerms (k : ℕ) : Real.exp (-a * k / b) = Real.exp (-(a / b) * k) := by congr 1; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-a * k / b)) b]
  simp_rw [hTerms]
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hbR.le)
  convert h' using 1 <;> field_simp [ha.ne', hbR.ne'] <;> ring

end PeriodicBands
