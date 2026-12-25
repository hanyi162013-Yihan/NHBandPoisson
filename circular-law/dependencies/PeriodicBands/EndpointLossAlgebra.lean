module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-! # The two-dimensional Cauchy-Schwarz calculation for an endpoint volume lower bound -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option maxHeartbeats 1800000

theorem endpoint_energy_product_lower {α β A c t f : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hTriangle : α ≤ c + t * A) (hF : c ^ 2 + t ^ 2 * β ^ 2 ≤ f) :
    α ^ 2 * β ^ 2 ≤ (β ^ 2 + A ^ 2) * f := by
  have hMul := mul_le_mul_of_nonneg_right hTriangle hβ
  have hSq := pow_le_pow_left₀ (mul_nonneg hα hβ) hMul 2
  have hCS : ((c + t * A) * β) ^ 2 ≤ (c ^ 2 + t ^ 2 * β ^ 2) * (β ^ 2 + A ^ 2) := by
    nlinarith [sq_nonneg (c * A - t * β ^ 2)]
  have hLast := mul_le_mul_of_nonneg_left hF (add_nonneg (sq_nonneg β) (sq_nonneg A))
  nlinarith

end PeriodicBands
