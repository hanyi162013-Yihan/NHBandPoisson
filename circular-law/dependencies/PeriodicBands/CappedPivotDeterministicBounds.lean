module

public import PeriodicBands.WeightedPivotChartVolume

/-! # Shared capped-pivot bounds for the two deformed determinant arguments

This bundles the common minor choice, inverse estimate and two chart-volume
budgets. The spectral residual bound at the cap and the probabilistic Schur
estimates are separate parts of the manuscript and are not asserted here.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem capped_pivot_deterministic_bounds {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (cap : ℕ) :
    ∃ a : SquareMinorLabel N,
      a.1.val ≤ cap ∧ (squareMinorMatrix Q a).det ≠ 0 ∧
      Function.Injective a.2.1 ∧ Function.Injective a.2.2 ∧
      ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight ∧
      rectangularLogVolume (maximalColumnChart (Q.submatrix a.2.1 id) a.2.2) ≤
        (N : ℝ) * Real.log 2 / 2 ∧
      rectangularLogVolume (maximalColumnChart (Q.transpose.submatrix a.2.2 id) a.2.1) ≤
        (N : ℝ) * Real.log 2 / 2 ∧
      (∀ b : SquareMinorLabel N, b.1.val = a.1.val →
        ‖(squareMinorMatrix Q b).det‖ ≤ ‖(squareMinorMatrix Q a).det‖) ∧
      (∀ b : SquareMinorLabel N, b.1.val = a.1.val + 1 → b.1.val ≤ cap →
        ‖(squareMinorMatrix Q b).det‖ / ‖(squareMinorMatrix Q a).det‖ ≤ weight) := by
  obtain ⟨a, ha, hScore, hMax⟩ := capped_weighted_minor_exists Q weight cap
  have hInj := weighted_minor_coordinates_injective Q hWeight a hScore
  have hSame : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a := by
    intro b hb
    exact hMax b (by omega)
  refine ⟨a, ha, norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a hScore), hInj.1, hInj.2,
    weighted_maximal_minor_inverse_operator_bound Q hWeight a (fun b hb => hMax b (hb.trans ha)),
    weighted_pivot_row_chart_volume_bound Q hWeight a hScore hSame,
    weighted_pivot_transposed_row_chart_volume_bound Q hWeight a hScore hSame, ?_, ?_⟩
  · intro b hb
    exact weighted_minor_same_order_bound Q hWeight a b hb (hSame b hb)
  · intro b hb hCap
    exact weighted_minor_extension_ratio_bound Q hWeight a b hScore hb (hMax b hCap)

end PeriodicBands
