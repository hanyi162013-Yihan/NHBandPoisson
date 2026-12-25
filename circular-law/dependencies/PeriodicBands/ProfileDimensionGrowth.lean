module

public import PeriodicBands.OriginalNegativeTailLimit

/-! # Vanishing maximal variance forces the actual dimensions to diverge -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

theorem IndependentProfileSequence.size_tendsto_atTop (P : IndependentProfileSequence) :
    Tendsto P.size atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have hSmall := (tendsto_order.mp P.vanishing).2 (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hSmall] with n hn
  haveI := P.nonempty n
  have hDim := row_stochastic_dimension_lower_bound (P.S n) (P.entry_le n) (P.row_sum n)
  simp only [Fintype.card_fin] at hDim
  by_contra h
  have hSize : (P.size n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
  have hMul := mul_le_mul_of_nonneg_right hSize (P.epsilon_nonneg n)
  have hProd : P.epsilon n * ((k : ℝ) + 1) < 1 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hn
  nlinarith [P.epsilon_nonneg n]

theorem matrix_scalar_l2_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (z : ℂ) :
    ‖Matrix.scalar ι z‖ = ‖z‖ := by
  have h : Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
  rw [h, norm_smul, norm_one, mul_one]

end PeriodicBands
