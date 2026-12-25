module

public import PeriodicBands.CappedPivotDeterministicBounds
public import PeriodicBands.FiniteMatrixLeastSingularVector
public import PeriodicBands.MatrixReindexSingularValues

/-! # The cofactor argument at the cutoff of a capped weighted pivot -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem determinant_le_least_singular_mul_adjugate {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ matrixSingularValues A (n - 1) * ‖A.adjugate‖ := by
  obtain ⟨v, hv, hImage⟩ := finite_matrix_least_singular_unit_vector
    (by simpa only [Fintype.card_fin] using hn) A
  have hRestore : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v) = A.det • v := by
    change WithLp.toLp 2 (A.adjugate *ᵥ (A *ᵥ (v : Fin n → ℂ))) = _
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hImage' : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v‖ =
      matrixSingularValues A (n - 1) := by
    change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).toLinearMap v‖ = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simpa only [Fintype.card_fin] using hImage
  calc
    ‖A.det‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v)‖ := by rw [hRestore, norm_smul, hv, mul_one]
    _ ≤ ‖A.adjugate‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v‖ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate).le_opNorm _
    _ = _ := by rw [hImage']; ring

theorem bordered_minor_det_singular_quantile_bound {N k : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℂ) (rows cols : Fin (k + 1) ↪ Fin N)
    {B : ℝ} (hB : 0 ≤ B)
    (hMinor : ∀ r c : Fin k → Fin N, ‖(Q.submatrix r c).det‖ ≤ B) :
    ‖(Q.submatrix rows cols).det‖ ≤ (k + 1 : ℕ) * matrixSingularValues Q k * B := by
  have hDet := determinant_le_least_singular_mul_adjugate (by omega) (Q.submatrix rows cols)
  have hAdj := bordered_minor_adjugate_operator_bound Q rows cols hB hMinor
  have hSing := matrix_submatrix_embedding_singular_le rows cols Q k
  simp only [Nat.add_sub_cancel] at hDet
  have h := mul_le_mul hSing hAdj (norm_nonneg _) (Q.toEuclideanLin.singularValues_nonneg k)
  exact hDet.trans (by nlinarith)

theorem bordered_minor_ratio_singular_quantile_bound {N k : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℂ) (rows cols : Fin (k + 1) ↪ Fin N)
    {B : ℝ} (hB : 0 < B)
    (hMinor : ∀ r c : Fin k → Fin N, ‖(Q.submatrix r c).det‖ ≤ B) :
    ‖(Q.submatrix rows cols).det‖ / B ≤ (k + 1 : ℕ) * matrixSingularValues Q k := by
  exact (div_le_iff₀ hB).mpr (bordered_minor_det_singular_quantile_bound Q rows cols hB.le hMinor)

theorem weighted_pivot_border_ratio_singular_bound {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight)
    (a : SquareMinorLabel N) (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (rows cols : Fin (a.1.val + 1) ↪ Fin N) :
    ‖(Q.submatrix rows cols).det‖ / ‖(squareMinorMatrix Q a).det‖ ≤
      (a.1.val + 1 : ℕ) * matrixSingularValues Q a.1.val := by
  apply bordered_minor_ratio_singular_quantile_bound Q rows cols (weighted_minor_det_positive Q hWeight a ha)
  intro r c
  let b : SquareMinorLabel N := ⟨a.1, (r, c)⟩
  exact weighted_minor_same_order_bound Q hWeight a b rfl (hMax b rfl)

end PeriodicBands
