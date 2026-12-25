module

public import PeriodicBands.ExtendedMatrixLogArea

/-! # The actual original-law uniform square-log budget for C.11 and C.13 -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def planarSquareLogBudget (s : Set ℂ) (V : ℝ) : ℝ :=
  4 * (∫ z in s, ‖z‖ ^ 2) + 4 * volume.real s * V + 4 * Real.pi

theorem planarSquareLogBudget_nonneg (s : Set ℂ) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ planarSquareLogBudget s V := by
  unfold planarSquareLogBudget
  positivity

theorem original_uniform_extended_square_log_budget
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℝ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - varianceProfileMatrix S 0 p.1) (M - j - 1)) ^ 2
      ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≤ ENNReal.ofReal (planarSquareLogBudget s V) := by
  have h := original_extended_singular_log_planar_square_bound hM laws S hS s hs hz2
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hDiv : (∑ i, ∑ j, S i j) / (M : ℝ) ≤ V := (div_le_iff₀ hMR).mpr hTotal
  have hBound : (4 * volume.real s) * ((∑ i, ∑ j, S i j) / M) ≤ (4 * volume.real s) * V :=
    mul_le_mul_of_nonneg_left hDiv (mul_nonneg (by norm_num) measureReal_nonneg)
  unfold planarSquareLogBudget
  calc
    _ = 4 * (∫ z in s, ‖z‖ ^ 2) + (4 * volume.real s) * ((∑ i, ∑ j, S i j) / M) + 4 * Real.pi := by ring
    _ ≤ _ := by linarith

theorem original_uniform_extended_square_log_budget_matrix_minus_shift
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℝ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ^ 2
      ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≤ ENNReal.ofReal (planarSquareLogBudget s V) := by
  have he (p : (Fin M × Fin M → ℝ) × ℂ) (j : ℕ) :
      matrixSingularValues (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) j =
        matrixSingularValues (Matrix.scalar (Fin M) p.2 - varianceProfileMatrix S 0 p.1) j := by
    rw [← neg_sub (Matrix.scalar (Fin M) p.2) (varianceProfileMatrix S 0 p.1), matrix_singular_neg_eq]
  simp_rw [he]
  exact original_uniform_extended_square_log_budget hM laws S hS hTotal s hs hz2

theorem original_extended_square_log_finite
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℝ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ^ 2
      ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (original_uniform_extended_square_log_budget_matrix_minus_shift hM laws S hS hTotal s hs hz2)

end PeriodicBands
