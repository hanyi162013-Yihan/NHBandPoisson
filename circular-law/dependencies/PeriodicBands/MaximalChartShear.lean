module

public import PeriodicBands.MaximalColumnChartVolume
public import PeriodicBands.BlockShearGraphVolume

/-! # A maximal coordinate chart gives linear graph-volume costs for both elimination shears -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem rectangular_log_volume_column_equiv {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
    (A : Matrix ι κ ℂ) (e : ν ≃ κ) :
    rectangularLogVolume (A.submatrix id e) = rectangularLogVolume A := by
  have hGram : A.submatrix id e * (A.submatrix id e).conjTranspose = A * A.conjTranspose := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    simp only [Matrix.submatrix_id_id]
  unfold rectangularLogVolume
  rw [hGram]

theorem identity_row_chart_log_volume {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    rectangularLogVolume (Matrix.fromCols (1 : Matrix (Fin p) (Fin p) ℂ) X) =
      rectangularGraphLogVolume X := by
  unfold rectangularLogVolume rectangularGraphLogVolume
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul]

theorem maximal_chart_pivot_order {r k q : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (e : (Fin r ⊕ Fin q) ≃ Fin k) (hPivot : ∀ i, e (Sum.inl i) = c i) :
    (maximalColumnChart P c).submatrix id e =
      Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℂ)
        ((maximalColumnChart P c).submatrix id (e ∘ Sum.inr)) := by
  have hId := maximal_column_chart_pivot_identity P c hDet
  ext i j
  rcases j with j | j
  · change maximalColumnChart P c i (e (Sum.inl j)) = (1 : Matrix (Fin r) (Fin r) ℂ) i j
    rw [hPivot]
    exact congrFun (congrFun hId i) j
  · rfl

theorem maximal_chart_off_diagonal_volume_bound {r k q : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖)
    (e : (Fin r ⊕ Fin q) ≃ Fin k) (hPivot : ∀ i, e (Sum.inl i) = c i) :
    rectangularGraphLogVolume ((maximalColumnChart P c).submatrix id (e ∘ Sum.inr)) ≤
      (k : ℝ) * Real.log 2 / 2 := by
  have hEq : rectangularGraphLogVolume ((maximalColumnChart P c).submatrix id (e ∘ Sum.inr)) =
      rectangularLogVolume (maximalColumnChart P c) := by
    rw [← identity_row_chart_log_volume, ← maximal_chart_pivot_order P c hDet e hPivot,
      rectangular_log_volume_column_equiv]
  rw [hEq]
  exact maximal_column_chart_row_log_volume_bound P c hDet hMax

theorem maximal_chart_shear_volume_bounds {r k q : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖)
    (e : (Fin r ⊕ Fin q) ≃ Fin k) (hPivot : ∀ i, e (Sum.inl i) = c i) :
    let X := (maximalColumnChart P c).submatrix id (e ∘ Sum.inr)
    graphLogVolume (upperBlockShear X) ≤ 2 * k * Real.log 2 ∧
      graphLogVolume (upperBlockShear X)⁻¹ ≤ 2 * k * Real.log 2 := by
  let X := (maximalColumnChart P c).submatrix id (e ∘ Sum.inr)
  have hX := maximal_chart_off_diagonal_volume_bound P c hDet hMax e hPivot
  have h := upper_block_shear_graph_volume_bound X
  have hi := upper_block_shear_inverse_graph_volume_bound X
  have hDim : r + q = k := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  rw [hDim] at h hi
  constructor <;> dsimp only [X] at h hi ⊢ <;> nlinarith

end PeriodicBands
