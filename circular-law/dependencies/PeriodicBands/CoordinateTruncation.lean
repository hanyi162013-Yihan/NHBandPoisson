module

public import PeriodicBands.CoordinateVectorInclusions

/-! # Quantitative coordinate truncation in the actual Euclidean norm -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def truncateCoordinates {w : ℕ} (S : Finset (Fin w)) (x : EuclideanSpace ℂ (Fin w)) :
    EuclideanSpace ℂ (Fin w) := WithLp.toLp 2 (fun i => if i ∈ S then x i else 0)

theorem truncateCoordinates_supported {w : ℕ} (S : Finset (Fin w)) (x : EuclideanSpace ℂ (Fin w))
    (i : Fin w) (hi : i ∉ S) : truncateCoordinates S x i = 0 := by
  change (if i ∈ S then x i else 0) = 0
  exact if_neg hi

theorem coordinate_truncation_error_bound {w : ℕ} (S : Finset (Fin w)) (x : EuclideanSpace ℂ (Fin w))
    {β : ℝ} (hβ : 0 ≤ β) (hSmall : ∀ i, i ∉ S → ‖x i‖ ≤ β) :
    ‖x - truncateCoordinates S x‖ ≤ Real.sqrt (w : ℝ) * β := by
  have hEach (i : Fin w) : ‖(x - truncateCoordinates S x) i‖ ≤ β := by
    change ‖x i - (if i ∈ S then x i else 0)‖ ≤ β
    by_cases hi : i ∈ S
    · simpa only [if_pos hi, sub_self, norm_zero] using hβ
    · simpa only [if_neg hi, sub_zero] using hSmall i hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hβ)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  calc
    (∑ i, ‖(x - truncateCoordinates S x) i‖ ^ 2) ≤ ∑ _i : Fin w, β ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hEach i) 2)
    _ = _ := by simp

end PeriodicBands
