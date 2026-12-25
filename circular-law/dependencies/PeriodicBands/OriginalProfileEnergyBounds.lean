module

public import PeriodicBands.IndependentProfileSequence
public import PeriodicBands.OriginalPlanarLogBudget

/-! # Uniform original Frobenius budgets, including deterministic shifts -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem varianceProfileMatrix_add_mean (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (x : ι × ι → ℝ) :
    varianceProfileMatrix S D x = varianceProfileMatrix S 0 x + D := by
  ext i j
  simp only [varianceProfileMatrix, Matrix.add_apply, Matrix.zero_apply, add_zero]

theorem varianceProfileMatrix_energy_bound (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (x : ι × ι → ℝ) :
    matrixFrobeniusSq (varianceProfileMatrix S D x) ≤
      2 * matrixFrobeniusSq (varianceProfileMatrix S 0 x) + 2 * matrixFrobeniusSq D := by
  rw [varianceProfileMatrix_add_mean]
  have h := matrixFrobeniusSq_sub_le (varianceProfileMatrix S 0 x) (-D)
  simpa only [sub_neg_eq_add, matrixFrobeniusSq_neg] using h

theorem original_profile_energy_mean_bound (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ) :
    (∫ x, matrixFrobeniusSq (varianceProfileMatrix S D x) ∂originalFlatEntryMeasure laws) ≤
      2 * (∑ i, ∑ j, S i j) + 2 * matrixFrobeniusSq D := by
  have hNoise := original_profile_energy_integrable laws S 0
  have hMajor : Integrable (fun x => 2 * matrixFrobeniusSq (varianceProfileMatrix S 0 x) +
      2 * matrixFrobeniusSq D) (originalFlatEntryMeasure laws) :=
    (hNoise.const_mul 2).add (integrable_const _)
  have h := integral_mono (original_profile_energy_integrable laws S D) hMajor
    (fun x => varianceProfileMatrix_energy_bound S D x)
  have hFirst : Integrable (fun x => 2 * matrixFrobeniusSq (varianceProfileMatrix S 0 x))
      (originalFlatEntryMeasure laws) := hNoise.const_mul 2
  rw [integral_add hFirst (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, original_profile_noise_energy_mean laws S hS] at h
  exact h

theorem independent_profile_shift_energy_bound (P : IndependentProfileSequence) (n : ℕ)
    (laws : Fin (P.size n) × Fin (P.size n) → RealEntryLaw) (z : ℂ) :
    (∫ x, matrixFrobeniusSq (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z) x)
      ∂originalFlatEntryMeasure laws) ≤ 2 * (1 + ‖z‖ ^ 2) * P.size n := by
  have h := original_profile_energy_mean_bound laws (P.S n) (P.nonneg n) (Matrix.scalar (Fin (P.size n)) z)
  rw [matrixFrobeniusSq_scalar] at h
  simp only [P.row_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h.trans_eq (by ring)

end PeriodicBands
