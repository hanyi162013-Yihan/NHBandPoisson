module

public import PeriodicBands.SchurInverseFormula
public import PeriodicBands.MatrixSingularWeyl

/-! # Ordered singular-value propagation through the Schur inverse

Allocating q to every factor and every summand of (C.30) uses 13q
indices in total. All quantities are the actual matrix singular values.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem schur_inverse_singular_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B)) (q : ℕ) :
    matrixSingularValues (Matrix.fromBlocks A B C D)⁻¹ (13 * q) ≤
      matrixSingularValues A⁻¹ q +
      matrixSingularValues A⁻¹ q * matrixSingularValues B q *
        matrixSingularValues (D - C * A⁻¹ * B)⁻¹ q * matrixSingularValues C q *
        matrixSingularValues A⁻¹ q +
      matrixSingularValues A⁻¹ q * matrixSingularValues B q *
        matrixSingularValues (D - C * A⁻¹ * B)⁻¹ q +
      matrixSingularValues (D - C * A⁻¹ * B)⁻¹ q * matrixSingularValues C q *
        matrixSingularValues A⁻¹ q + matrixSingularValues (D - C * A⁻¹ * B)⁻¹ q := by
  let P := (D - C * A⁻¹ * B)⁻¹
  have hAB : matrixSingularValues (A⁻¹ * B) (2 * q) ≤
      matrixSingularValues A⁻¹ q * matrixSingularValues B q := by
    simpa only [two_mul] using matrix_singular_mul_le A⁻¹ B q q
  have hABP : matrixSingularValues (A⁻¹ * B * P) (3 * q) ≤
      matrixSingularValues A⁻¹ q * matrixSingularValues B q * matrixSingularValues P q := by
    have h := matrix_singular_mul_le (A⁻¹ * B) P (2 * q) q
    rw [show 2 * q + q = 3 * q by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAB (P.toEuclideanLin.singularValues_nonneg q))
  have hABPC : matrixSingularValues (A⁻¹ * B * P * C) (4 * q) ≤
      matrixSingularValues A⁻¹ q * matrixSingularValues B q * matrixSingularValues P q *
        matrixSingularValues C q := by
    have h := matrix_singular_mul_le (A⁻¹ * B * P) C (3 * q) q
    rw [show 3 * q + q = 4 * q by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right hABP (C.toEuclideanLin.singularValues_nonneg q))
  have hABPCA : matrixSingularValues (A⁻¹ * B * P * C * A⁻¹) (5 * q) ≤
      matrixSingularValues A⁻¹ q * matrixSingularValues B q * matrixSingularValues P q *
        matrixSingularValues C q * matrixSingularValues A⁻¹ q := by
    have h := matrix_singular_mul_le (A⁻¹ * B * P * C) A⁻¹ (4 * q) q
    rw [show 4 * q + q = 5 * q by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right hABPC (A⁻¹.toEuclideanLin.singularValues_nonneg q))
  have hPC : matrixSingularValues (P * C) (2 * q) ≤
      matrixSingularValues P q * matrixSingularValues C q := by
    simpa only [two_mul] using matrix_singular_mul_le P C q q
  have hPCA : matrixSingularValues (P * C * A⁻¹) (3 * q) ≤
      matrixSingularValues P q * matrixSingularValues C q * matrixSingularValues A⁻¹ q := by
    have h := matrix_singular_mul_le (P * C) A⁻¹ (2 * q) q
    rw [show 2 * q + q = 3 * q by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right hPC (A⁻¹.toEuclideanLin.singularValues_nonneg q))
  have hTop : matrixSingularValues (A⁻¹ + A⁻¹ * B * P * C * A⁻¹) (6 * q) ≤
      matrixSingularValues A⁻¹ q +
        matrixSingularValues A⁻¹ q * matrixSingularValues B q * matrixSingularValues P q *
          matrixSingularValues C q * matrixSingularValues A⁻¹ q := by
    have h := matrix_singular_add_le A⁻¹ (A⁻¹ * B * P * C * A⁻¹) q (5 * q)
    rw [show q + 5 * q = 6 * q by omega] at h
    exact h.trans (add_le_add le_rfl hABPCA)
  rw [schur_actual_inverse A B C D hA hP]
  change matrixSingularValues
      (Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * P * C * A⁻¹) (-(A⁻¹ * B * P)) (-(P * C * A⁻¹)) P)
      (13 * q) ≤ _
  have h := fromBlocks_singular_le (A⁻¹ + A⁻¹ * B * P * C * A⁻¹)
    (-(A⁻¹ * B * P)) (-(P * C * A⁻¹)) P (6 * q) (3 * q) (3 * q) q
  rw [show 6 * q + 3 * q + 3 * q + q = 13 * q by omega,
    matrix_singular_neg_eq, matrix_singular_neg_eq] at h
  exact h.trans (add_le_add (add_le_add (add_le_add hTop hABP) hPCA) le_rfl)

theorem schur_inverse_singular_uniform_bound (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B)) (q : ℕ)
    {R : ℝ} (hR : 1 ≤ R) (hAI : matrixSingularValues A⁻¹ q ≤ R)
    (hB : matrixSingularValues B q ≤ R) (hC : matrixSingularValues C q ≤ R)
    (hPI : matrixSingularValues (D - C * A⁻¹ * B)⁻¹ q ≤ R) :
    matrixSingularValues (Matrix.fromBlocks A B C D)⁻¹ (13 * q) ≤ 5 * R ^ 5 := by
  have hR0 : 0 ≤ R := by linarith
  have h1 : R ≤ R ^ 5 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 5 by omega)
  have h3 : R ^ 3 ≤ R ^ 5 := pow_le_pow_right₀ hR (by omega)
  have hNonneg (M : Matrix ι ι ℂ) := M.toEuclideanLin.singularValues_nonneg q
  calc
    _ ≤ R + R * R * R * R * R + R * R * R + R * R * R + R := by
      apply (schur_inverse_singular_bound A B C D hA hP q).trans
      gcongr <;> first | assumption | exact LinearMap.singularValues_nonneg _ _
    _ ≤ _ := by nlinarith

end PeriodicBands
