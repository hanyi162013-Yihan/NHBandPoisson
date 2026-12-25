module

public import PeriodicBands.ComplexExtendedMatrixLogArea
public import PeriodicBands.OriginalPlanarLogBudget

/-! # The actual original-law uniform square-log budget for C.11 and C.13 -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_uniform_extended_square_log_budget
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℂ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - complexVarianceProfileMatrix S 0 p.1) (M - j - 1)) ^ 2
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≤ ENNReal.ofReal (planarSquareLogBudget s V) := by
  have h := complex_extended_singular_log_planar_square_bound hM laws S hS s hs hz2
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hDiv : (∑ i, ∑ j, S i j) / (M : ℝ) ≤ V := (div_le_iff₀ hMR).mpr hTotal
  have hBound : (4 * volume.real s) * ((∑ i, ∑ j, S i j) / M) ≤ (4 * volume.real s) * V :=
    mul_le_mul_of_nonneg_left hDiv (mul_nonneg (by norm_num) measureReal_nonneg)
  unfold planarSquareLogBudget
  calc
    _ = 4 * (∫ z in s, ‖z‖ ^ 2) + (4 * volume.real s) * ((∑ i, ∑ j, S i j) / M) + 4 * Real.pi := by ring
    _ ≤ _ := by linarith

theorem complex_uniform_extended_square_log_budget_matrix_minus_shift
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℂ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ^ 2
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≤ ENNReal.ofReal (planarSquareLogBudget s V) := by
  have he (p : (Fin M × Fin M → ℂ) × ℂ) (j : ℕ) :
      matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) j =
        matrixSingularValues (Matrix.scalar (Fin M) p.2 - complexVarianceProfileMatrix S 0 p.1) j := by
    rw [← neg_sub (Matrix.scalar (Fin M) p.2) (complexVarianceProfileMatrix S 0 p.1), matrix_singular_neg_eq]
  simp_rw [he]
  exact complex_uniform_extended_square_log_budget hM laws S hS hTotal s hs hz2

theorem complex_extended_square_log_finite
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℂ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (complexVarianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ^ 2
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (complex_uniform_extended_square_log_budget_matrix_minus_shift hM laws S hS hTotal s hs hz2)

end PeriodicBands
