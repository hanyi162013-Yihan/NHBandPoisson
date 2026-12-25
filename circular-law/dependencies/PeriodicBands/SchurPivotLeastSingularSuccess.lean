module

public import PeriodicBands.SchurInverseNormBounds
public import PeriodicBands.LeastSingularInverseNorm

/-! # A fresh pivot's least singular value gives actual prefix success -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem schur_prefix_inverse_of_pivot_least_singular
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w a k : ℕ}
    (hw : 2 ≤ w) (hak : a ≤ k) (A : Matrix ι ι ℂ) (B : Matrix ι (Fin w) ℂ)
    (C : Matrix (Fin w) ι ℂ) (D : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsUnit A) (hAI : ‖A⁻¹‖ ≤ (w : ℝ) ^ a)
    (hB : ‖B‖ ≤ (w : ℝ) ^ a) (hC : ‖C‖ ≤ (w : ℝ) ^ a)
    (hLeast : 1 / (w : ℝ) ^ k ≤ matrixSingularValues (D - C * A⁻¹ * B) (w - 1)) :
    IsUnit (Matrix.fromBlocks A B C D) ∧
      ‖(Matrix.fromBlocks A B C D)⁻¹‖ ≤ (w : ℝ) ^ (5 * k + 3) := by
  have hwPos : 0 < w := by omega
  have hwR : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have ht : 0 < 1 / (w : ℝ) ^ k := by positivity
  have hP := isUnit_of_least_singular_lower hwPos (D - C * A⁻¹ * B) ht hLeast
  have hInv := inverse_operator_norm_of_least_singular_lower hwPos (D - C * A⁻¹ * B) ht hLeast
  simp only [one_div_one_div] at hInv
  have hPow := pow_le_pow_right₀ hw1 hak
  exact ⟨schur_prefix_isUnit A B C D hA hP,
    schur_inverse_norm_polynomial A B C D hA hP hwR k
      (hAI.trans hPow) (hB.trans hPow) (hC.trans hPow) hInv⟩

end PeriodicBands
