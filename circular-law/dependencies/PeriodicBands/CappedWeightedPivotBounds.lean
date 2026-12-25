module

public import PeriodicBands.CappedWeightedMinorInverse

/-! # The common deterministic capped pivot and its permitted one-step extensions -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem capped_weighted_pivot_exists {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (cap : ℕ) :
    ∃ a : SquareMinorLabel N, a.1.val ≤ cap ∧ (squareMinorMatrix Q a).det ≠ 0 ∧
      Function.Injective a.2.1 ∧ Function.Injective a.2.2 ∧
      ‖(squareMinorMatrix Q a)⁻¹‖ ≤ a.1.val / weight ∧
      ∀ b : SquareMinorLabel N, b.1.val ≤ cap →
        weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a := by
  obtain ⟨a, ha, hScore, hMax⟩ := capped_weighted_minor_exists Q weight cap
  have hInj := weighted_minor_coordinates_injective Q hWeight a hScore
  exact ⟨a, ha, norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a hScore),
    hInj.1, hInj.2, weighted_maximal_minor_inverse_operator_bound Q hWeight a
      (fun b hb => hMax b (hb.trans ha)), hMax⟩

theorem weighted_minor_extension_det_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a b : SquareMinorLabel N)
    (hOrder : b.1.val = a.1.val + 1)
    (hMax : weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q b).det‖ ≤ weight * ‖(squareMinorMatrix Q a).det‖ := by
  have h := weighted_minor_cross_bound Q hWeight a b hMax
  have hPow := congrArg (fun r : ℕ => weight ^ r) hOrder
  have h' : ‖(squareMinorMatrix Q b).det‖ * weight ^ a.1.val ≤
      (weight * ‖(squareMinorMatrix Q a).det‖) * weight ^ a.1.val := by
    calc
      _ ≤ ‖(squareMinorMatrix Q a).det‖ * weight ^ b.1.val := h
      _ = _ := by rw [hPow, pow_succ]; ring
  exact (mul_le_mul_iff_left₀ (pow_pos hWeight _)).mp h'

theorem weighted_minor_extension_ratio_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a b : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a) (hOrder : b.1.val = a.1.val + 1)
    (hMax : weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q b).det‖ / ‖(squareMinorMatrix Q a).det‖ ≤ weight := by
  exact (div_le_iff₀ (weighted_minor_det_positive Q hWeight a ha)).mpr
    (weighted_minor_extension_det_bound Q hWeight a b hOrder hMax)

theorem bordered_minor_adjugate_entry_bound {N k : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (rows cols : Fin (k + 1) → Fin N) {B : ℝ}
    (hMinor : ∀ r c : Fin k → Fin N, ‖(Q.submatrix r c).det‖ ≤ B)
    (i j : Fin (k + 1)) : ‖(Q.submatrix rows cols).adjugate i j‖ ≤ B := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hMinor (rows ∘ j.succAbove) (cols ∘ i.succAbove)

theorem bordered_minor_adjugate_operator_bound {N k : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (rows cols : Fin (k + 1) → Fin N) {B : ℝ} (hB : 0 ≤ B)
    (hMinor : ∀ r c : Fin k → Fin N, ‖(Q.submatrix r c).det‖ ≤ B) :
    ‖(Q.submatrix rows cols).adjugate‖ ≤ (k + 1 : ℕ) * B :=
  square_operator_le_dimension_mul_entry_bound _ hB (bordered_minor_adjugate_entry_bound Q rows cols hMinor)

end PeriodicBands
