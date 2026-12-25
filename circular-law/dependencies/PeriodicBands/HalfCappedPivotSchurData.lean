module

public import PeriodicBands.PivotSchurBelowCap

/-! # The half-capped pivot and both actual deterministic Schur-residual cases exist -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem half_capped_pivot_schur_data {N : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight) :
    ∃ a : SquareMinorLabel N, a.1.val ≤ N / 2 ∧ 1 ≤ weightedSquareMinorScore Q weight a ∧
      (∀ b : SquareMinorLabel N, b.1.val ≤ N / 2 →
        weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) ∧
      ∃ eRows eCols : (Fin a.1.val ⊕ Fin (N - a.1.val)) ≃ Fin N,
        (∀ i, eRows (Sum.inl i) = a.2.1 i) ∧ (∀ j, eCols (Sum.inl j) = a.2.2 j) ∧
        (squareMinorMatrix Q a).det ≠ 0 ∧
        ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight ∧
        (a.1.val < N / 2 → ‖pivotSchurResidual Q a eRows eCols‖ ≤ N * weight) ∧
        (a.1.val = N / 2 → ‖pivotSchurResidual Q a eRows eCols‖ ≤
          (N : ℝ) ^ 2 * Real.exp (2 * graphLogVolume Q / N)) := by
  obtain ⟨a, ha, hScore, hMax⟩ := capped_weighted_minor_exists Q weight (N / 2)
  have hInj := weighted_minor_coordinates_injective Q hWeight a hScore
  obtain ⟨eRows, hRows⟩ := finite_pivot_order_exists a.2.1 hInj.1
  obtain ⟨eCols, hCols⟩ := finite_pivot_order_exists a.2.2 hInj.2
  refine ⟨a, ha, hScore, hMax, eRows, eCols, hRows, hCols,
    norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a hScore),
    weighted_maximal_minor_inverse_operator_bound Q hWeight a (fun b hb => hMax b (hb.trans ha)), ?_, ?_⟩
  · intro hBelow
    exact weighted_pivot_below_cap_schur_operator_bound Q hWeight (N / 2) (Nat.div_le_self N 2)
      a hScore hBelow hMax eRows eCols hRows hCols
  · intro hOrder
    exact half_pivot_actual_schur_operator_bound hN Q hWeight a hScore
      (fun b hb => hMax b (by omega)) hOrder eRows eCols hRows hCols

end PeriodicBands
