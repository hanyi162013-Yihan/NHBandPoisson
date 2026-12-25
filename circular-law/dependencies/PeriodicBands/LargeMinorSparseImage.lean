module

public import PeriodicBands.SortedRowMinor
public import PeriodicBands.GraphVolumeInverseBound
public import PeriodicBands.CoordinateVectorInclusions

/-! # A large support minor forces a lower bound on every supported vector -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem large_row_minor_gives_sparse_lower_image {k w : ℕ} (hk : 0 < k)
    (A : Matrix (Fin w) (Fin w) ℂ) (c : Fin k ↪o Fin w) {τ : ℝ}
    (hMinor : HasLargeRowMinor τ (A.submatrix id c)) (x : EuclideanSpace ℂ (Fin k)) :
    (τ ^ k / ((k : ℝ) * gramVolume A)) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (extendCoordinates c.toEmbedding x)‖ := by
  obtain ⟨r, hDet⟩ := hMinor.ordered
  have hB : (A.submatrix id c).submatrix r id = A.submatrix r c := rfl
  rw [hB] at hDet
  let B := A.submatrix r c
  have hG : gramVolume B ≤ gramVolume A := coordinate_compression_gramVolume_le A r c
  have hMain := determinant_mul_vector_norm_le_graph_image B x
  have hImage := compressed_matrix_image_norm_le A r c x
  have hFirst := mul_le_mul_of_nonneg_right hDet (norm_nonneg x)
  have hLast : ((k : ℝ) * gramVolume B) * ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B x‖ ≤
      ((k : ℝ) * gramVolume A) *
        ‖Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) A (extendCoordinates c.toEmbedding x)‖ := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) hImage
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (gramVolume_nonneg A))
  have hDen : 0 < (k : ℝ) * gramVolume A := mul_pos (by exact_mod_cast hk) (gramVolume_pos A)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hDen).mpr
  simpa only [mul_comm] using hFirst.trans (hMain.trans hLast)

end PeriodicBands
