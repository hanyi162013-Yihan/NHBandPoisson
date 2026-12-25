module

public import PeriodicBands.HalfCappedPivotSchurData
public import PeriodicBands.PivotLogDetVolumeBalance

/-! # Constructed weighted pivots satisfy the volume balance and actual Schur bounds -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem half_capped_pivot_volume_schur_data {N : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight) (hLarge : (N : ℝ) ≤ weight) :
    ∃ a : SquareMinorLabel N, a.1.val ≤ N / 2 ∧ 1 ≤ weightedSquareMinorScore Q weight a ∧
      (∀ b : SquareMinorLabel N, b.1.val ≤ N / 2 →
        weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) ∧
      ∃ eRows eCols : (Fin a.1.val ⊕ Fin (N - a.1.val)) ≃ Fin N,
        (∀ i, eRows (Sum.inl i) = a.2.1 i) ∧ (∀ j, eCols (Sum.inl j) = a.2.2 j) ∧
        (squareMinorMatrix Q a).det ≠ 0 ∧
        ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight ∧
        |graphLogVolume Q - Real.log ‖(squareMinorMatrix Q a).det‖ -
          graphLogVolume (pivotSchurResidual Q a eRows eCols)| ≤ 5 * N * Real.log 2 ∧
        (a.1.val < N / 2 → ‖pivotSchurResidual Q a eRows eCols‖ ≤ N * weight) ∧
        (a.1.val = N / 2 → ‖pivotSchurResidual Q a eRows eCols‖ ≤
          (N : ℝ) ^ 2 * Real.exp (2 * graphLogVolume Q / N)) := by
  obtain ⟨a, ha, hScore, hMax, eRows, eCols, hRows, hCols, hDet, hInv, hBelow, hAt⟩ :=
    half_capped_pivot_schur_data hN Q hWeight
  exact ⟨a, ha, hScore, hMax, eRows, eCols, hRows, hCols, hDet, hInv,
    weighted_pivot_log_det_volume_balance Q hWeight hLarge a hScore
      (fun b hb => hMax b (hb.trans ha)) eRows eCols hRows hCols, hBelow, hAt⟩

theorem full_capped_pivot_volume_schur_data {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight) (hLarge : (N : ℝ) ≤ weight) :
    ∃ a : SquareMinorLabel N, 1 ≤ weightedSquareMinorScore Q weight a ∧
      (∀ b : SquareMinorLabel N, weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) ∧
      ∃ eRows eCols : (Fin a.1.val ⊕ Fin (N - a.1.val)) ≃ Fin N,
        (∀ i, eRows (Sum.inl i) = a.2.1 i) ∧ (∀ j, eCols (Sum.inl j) = a.2.2 j) ∧
        (squareMinorMatrix Q a).det ≠ 0 ∧
        ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight ∧
        |graphLogVolume Q - Real.log ‖(squareMinorMatrix Q a).det‖ -
          graphLogVolume (pivotSchurResidual Q a eRows eCols)| ≤ 5 * N * Real.log 2 ∧
        ‖pivotSchurResidual Q a eRows eCols‖ ≤ N * weight := by
  obtain ⟨a, ha, hScore, hMax⟩ := capped_weighted_minor_exists Q weight N
  have hInj := weighted_minor_coordinates_injective Q hWeight a hScore
  obtain ⟨eRows, hRows⟩ := finite_pivot_order_exists a.2.1 hInj.1
  obtain ⟨eCols, hCols⟩ := finite_pivot_order_exists a.2.2 hInj.2
  have hMaxAll (b : SquareMinorLabel N) := hMax b (Nat.le_of_lt_succ b.1.isLt)
  refine ⟨a, hScore, hMaxAll, eRows, eCols, hRows, hCols,
    norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a hScore),
    weighted_maximal_minor_inverse_operator_bound Q hWeight a (fun b _ => hMaxAll b),
    weighted_pivot_log_det_volume_balance Q hWeight hLarge a hScore (fun b _ => hMaxAll b)
      eRows eCols hRows hCols, ?_⟩
  by_cases hBelow : a.1.val < N
  · exact weighted_pivot_below_cap_schur_operator_bound Q hWeight N le_rfl a hScore hBelow hMax
      eRows eCols hRows hCols
  · have hOrder : a.1.val = N := by omega
    have hZero : pivotSchurResidual Q a eRows eCols = 0 := by
      ext i j
      have hi := i.isLt
      omega
    rw [hZero, norm_zero]
    positivity

end PeriodicBands
