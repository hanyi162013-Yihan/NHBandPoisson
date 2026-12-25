module

public import PeriodicBands.LargeMinorSparseImage

/-! # Paying the deformation graph volume and the actual noise energy separately -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem deformed_graphLogVolume_le {w : ℕ} (Z D : Matrix (Fin w) (Fin w) ℂ)
    {E : ℝ} (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ E) :
    graphLogVolume (Z + D) ≤ graphLogVolume D + E / 2 + (w : ℝ) * Real.log 2 := by
  have hAdd := graphLogVolume_add_le Z D
  have hNoise := graphLogVolume_le_half_energy Z
  simp only [Fintype.card_fin] at hAdd
  linarith

theorem deformed_gramVolume_le_exp {w : ℕ} (Z D : Matrix (Fin w) (Fin w) ℂ)
    {E : ℝ} (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ E) :
    gramVolume (Z + D) ≤ Real.exp (graphLogVolume D + E / 2 + (w : ℝ) * Real.log 2) := by
  rw [← exp_graphLogVolume]
  exact Real.exp_le_exp.mpr (deformed_graphLogVolume_le Z D hEnergy)

theorem deformed_operator_le {w : ℕ} (Z D : Matrix (Fin w) (Fin w) ℂ)
    {E : ℝ} (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ E) :
    ‖Z + D‖ ≤ (w : ℝ) * Real.exp (graphLogVolume D) + Real.sqrt E := by
  have hZ := (rectangular_l2_operator_le_sqrt_energy Z).trans (Real.sqrt_le_sqrt hEnergy)
  have hD := matrix_operator_le_dimension_mul_gramVolume D
  rw [← exp_graphLogVolume] at hD
  exact (norm_add_le Z D).trans (by linarith)

theorem deformed_sparse_lower_image {k w : ℕ} (hk : 0 < k) (Z D : Matrix (Fin w) (Fin w) ℂ)
    (c : Fin k ↪o Fin w) {τ E : ℝ} (hτ : 0 ≤ τ)
    (hMinor : HasLargeRowMinor τ ((Z + D).submatrix id c))
    (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ E) (x : EuclideanSpace ℂ (Fin k)) :
    (τ ^ k / ((k : ℝ) * Real.exp (graphLogVolume D + E / 2 + (w : ℝ) * Real.log 2))) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (Z + D) (extendCoordinates c.toEmbedding x)‖ := by
  have hG := deformed_gramVolume_le_exp Z D hEnergy
  have hDen : 0 < (k : ℝ) * gramVolume (Z + D) := mul_pos (by exact_mod_cast hk) (gramVolume_pos _)
  have hRat := div_le_div_of_nonneg_left (pow_nonneg hτ k) hDen
    (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg k))
  exact (mul_le_mul_of_nonneg_right hRat (norm_nonneg x)).trans
    (large_row_minor_gives_sparse_lower_image hk (Z + D) c hMinor x)

end PeriodicBands
