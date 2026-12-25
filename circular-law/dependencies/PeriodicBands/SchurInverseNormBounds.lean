module

public import PeriodicBands.SchurInverseFormula
public import PeriodicBands.EuclideanBlockPadding

/-! # Polynomial norm control in the Schur-prefix induction -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem schur_deformation_norm_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    ‖D - C * A⁻¹ * B‖ ≤ ‖D‖ + ‖C‖ * ‖A⁻¹‖ * ‖B‖ := by
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))))

theorem schur_inverse_norm_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B)) :
    ‖(Matrix.fromBlocks A B C D)⁻¹‖ ≤
      ‖A⁻¹‖ + ‖A⁻¹‖ * ‖B‖ * ‖(D - C * A⁻¹ * B)⁻¹‖ * ‖C‖ * ‖A⁻¹‖ +
      ‖A⁻¹‖ * ‖B‖ * ‖(D - C * A⁻¹ * B)⁻¹‖ +
      ‖(D - C * A⁻¹ * B)⁻¹‖ * ‖C‖ * ‖A⁻¹‖ + ‖(D - C * A⁻¹ * B)⁻¹‖ := by
  let P := (D - C * A⁻¹ * B)⁻¹
  have hABP : ‖A⁻¹ * B * P‖ ≤ ‖A⁻¹‖ * ‖B‖ * ‖P‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hABPC : ‖A⁻¹ * B * P * C‖ ≤ ‖A⁻¹‖ * ‖B‖ * ‖P‖ * ‖C‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hABP (norm_nonneg _))
  have hABPCA : ‖A⁻¹ * B * P * C * A⁻¹‖ ≤ ‖A⁻¹‖ * ‖B‖ * ‖P‖ * ‖C‖ * ‖A⁻¹‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hABPC (norm_nonneg _))
  have hPCA : ‖P * C * A⁻¹‖ ≤ ‖P‖ * ‖C‖ * ‖A⁻¹‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  rw [schur_actual_inverse A B C D hA hP]
  apply (fromBlocks_operator_norm_le _ _ _ _).trans
  simp only [norm_neg]
  exact add_le_add (add_le_add (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl hABPCA)) hABP) hPCA) le_rfl

theorem schur_inverse_norm_uniform_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B))
    {R : ℝ} (hR : 1 ≤ R) (hAI : ‖A⁻¹‖ ≤ R) (hB : ‖B‖ ≤ R)
    (hC : ‖C‖ ≤ R) (hPI : ‖(D - C * A⁻¹ * B)⁻¹‖ ≤ R) :
    ‖(Matrix.fromBlocks A B C D)⁻¹‖ ≤ 5 * R ^ 5 := by
  have hR0 : 0 ≤ R := by linarith
  have h1 : R ≤ R ^ 5 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 5 by omega)
  have h3 : R ^ 3 ≤ R ^ 5 := pow_le_pow_right₀ hR (by omega)
  calc
    _ ≤ R + R * R * R * R * R + R * R * R + R * R * R + R := by
      apply (schur_inverse_norm_bound A B C D hA hP).trans
      gcongr
    _ ≤ _ := by nlinarith

theorem schur_inverse_norm_polynomial (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B))
    {M : ℝ} (hM : 2 ≤ M) (k : ℕ)
    (hAI : ‖A⁻¹‖ ≤ M ^ k) (hB : ‖B‖ ≤ M ^ k)
    (hC : ‖C‖ ≤ M ^ k) (hPI : ‖(D - C * A⁻¹ * B)⁻¹‖ ≤ M ^ k) :
    ‖(Matrix.fromBlocks A B C D)⁻¹‖ ≤ M ^ (5 * k + 3) := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have h5 : (5 : ℝ) ≤ M ^ 3 :=
    (by norm_num : (5 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hM 3)
  apply (schur_inverse_norm_uniform_bound A B C D hA hP (one_le_pow₀ hM1) hAI hB hC hPI).trans
  calc
    5 * (M ^ k) ^ 5 ≤ M ^ 3 * (M ^ k) ^ 5 := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = M ^ (5 * k + 3) := by rw [← pow_mul, pow_add]; ring

theorem schur_deformation_norm_polynomial (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    {M : ℝ} (hM : 2 ≤ M) (k : ℕ)
    (hAI : ‖A⁻¹‖ ≤ M ^ k) (hB : ‖B‖ ≤ M ^ k)
    (hC : ‖C‖ ≤ M ^ k) (hD : ‖D‖ ≤ M ^ k) :
    ‖D - C * A⁻¹ * B‖ ≤ M ^ (3 * k + 1) := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hPow : M ^ k ≤ (M ^ k) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hM1 : 1 ≤ M ^ k) (show 1 ≤ 3 by omega)
  calc
    _ ≤ M ^ k + M ^ k * M ^ k * M ^ k := by
      apply (schur_deformation_norm_bound A B C D).trans
      gcongr
    _ ≤ M * (M ^ k) ^ 3 := by nlinarith [pow_nonneg (pow_nonneg hM0 k) 3]
    _ = _ := by rw [← pow_mul, pow_add]; ring

end PeriodicBands
