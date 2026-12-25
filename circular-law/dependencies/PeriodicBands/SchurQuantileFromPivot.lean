module

public import PeriodicBands.InverseQuantilePowerBounds
public import PeriodicBands.MatrixQuantileBoundMonotonicity

/-! # A fresh pivot's original lower quantiles close one deterministic block step -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem schur_inverse_quantile_bound_from_original_pivot
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w M q₀ d : ℕ}
    (A : Matrix ι ι ℂ) (B : Matrix ι (Fin w) ℂ) (C : Matrix (Fin w) ι ℂ)
    (D : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B))
    (hq₀ : 0 < q₀) (hwM : w ≤ M) (hd : 1 ≤ d)
    {c K H : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hKc : 1 / c ≤ K) (hH : 1 ≤ H)
    (hAI : MatrixQuantileBound M q₀ K H d A⁻¹)
    (hB : (∑ i, ∑ j, ‖B i j‖ ^ 2) ≤ H ^ 2 * M)
    (hC : (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ H ^ 2 * M)
    (hPivot : ∀ j : Fin w, q₀ ≤ j.val →
      c * j.val / w ≤ matrixSingularValues (D - C * A⁻¹ * B) (w - j.val - 1)) :
    MatrixQuantileBound M (max 26 (13 * q₀))
      (5 * K ^ 5 * (26 : ℝ) ^ (5 * d)) H (5 * d) (Matrix.fromBlocks A B C D)⁻¹ := by
  exact schur_inverse_quantile_power_bound A B C D hA hP hK hH hAI
    (matrix_quantile_power_bound_of_energy hq₀ hd hK hH B hB)
    (matrix_quantile_power_bound_of_energy hq₀ hd hK hH C hC)
    (inverse_quantile_power_bound_of_original_lower (D - C * A⁻¹ * B) hP hq₀ hwM hd
      hc hK hKc hH hPivot)

end PeriodicBands
