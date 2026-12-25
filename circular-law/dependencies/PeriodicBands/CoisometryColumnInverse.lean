module

public import PeriodicBands.CramerColumnChart
public import PeriodicBands.RectangularOperatorEnergy

/-! # A maximal coisometry column minor has inverse norm at most the ambient dimension

The entrywise Cramer bound gives the sufficient coarse Frobenius estimate
sqrt(r*k) <= k. The sharper r*(k-r+1) count is unnecessary here.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem rectangular_l2_norm_self_mul_conjTranspose {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (A : Matrix κ ι ℂ) :
    ‖A * A.conjTranspose‖ = ‖A‖ * ‖A‖ := by
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
    Matrix.l2_opNorm_conjTranspose_mul_self A.conjTranspose

theorem coisometry_column_chart_inverse_norm {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (c : Fin r → Fin k) :
    ‖(P.submatrix id c)⁻¹‖ = ‖maximalColumnChart P c‖ := by
  let A := (P.submatrix id c)⁻¹
  have hMat : maximalColumnChart P c * (maximalColumnChart P c).conjTranspose = A * A.conjTranspose := by
    calc
      _ = A * (P * P.conjTranspose) * A.conjTranspose := by
        simp only [maximalColumnChart, Matrix.conjTranspose_mul, Matrix.mul_assoc, A]
      _ = _ := by rw [hP, Matrix.mul_one]
  have hNorm := congrArg norm hMat
  rw [rectangular_l2_norm_self_mul_conjTranspose, rectangular_l2_norm_self_mul_conjTranspose] at hNorm
  dsimp only [A] at hNorm
  nlinarith [norm_nonneg ((P.submatrix id c)⁻¹), norm_nonneg (maximalColumnChart P c)]

theorem coisometry_has_controlled_column_inverse {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r → Fin k, Function.Injective c ∧ (P.submatrix id c).det ≠ 0 ∧
      ‖(P.submatrix id c)⁻¹‖ ≤ k ∧ ∀ i j, ‖maximalColumnChart P c i j‖ ≤ 1 := by
  obtain ⟨c, hc, hDet, hEntries⟩ := coisometry_has_bounded_column_chart P hP
  have hrk : r ≤ k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc
  refine ⟨c, hc, hDet, ?_, hEntries⟩
  rw [coisometry_column_chart_inverse_norm P hP c]
  exact rectangular_l2_operator_unit_entry_bound _ hEntries hrk

end PeriodicBands
