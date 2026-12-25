module

public import PeriodicBands.RectangularEmbeddingGraphVolume
public import PeriodicBands.RectangularCrossProductGraph
public import PeriodicBands.FreshPolarShiftBudget
public import PeriodicBands.SchurInverseNormBounds

/-! # The exposed correction to a half-capped Schur residual has a small graph cost -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem schur_correction_graph_volume {r s : ℕ} (hrs : r ≤ s)
    (K : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin s) ℂ)
    (C : Matrix (Fin s) (Fin r) ℂ) (D : Matrix (Fin s) (Fin s) ℂ)
    (hInverse : ‖K⁻¹‖ ≤ 1) :
    graphLogVolume (D - C * K⁻¹ * B) ≤ graphLogVolume D +
      rectangularGraphLogVolume C + rectangularGraphLogVolume B + (s : ℝ) * Real.log 2 := by
  have hContract (x : EuclideanSpace ℂ (Fin r)) : ‖K⁻¹.toEuclideanLin x‖ ≤ ‖x‖ := by
    have h := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) K⁻¹).le_opNorm x
    change ‖(Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) K⁻¹).toLinearMap x‖ ≤ ‖K⁻¹‖ * ‖x‖ at h
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h
    simpa only [one_mul] using h.trans (mul_le_mul_of_nonneg_right hInverse (norm_nonneg x))
  have hRight := rectangular_graph_volume_precomp_contraction C K⁻¹ le_rfl hContract
  have hProduct := (rectangular_cross_product_graph_le hrs (C * K⁻¹) B).trans
    (add_le_add hRight le_rfl)
  have hAdd := graphLogVolume_sub_le D (C * K⁻¹ * B)
  linarith

theorem half_schur_correction_graph_volume {r s : ℕ} (hrs : r ≤ s)
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (K : Matrix (Fin r) (Fin r) ℂ) (hInverse : ‖K⁻¹‖ ≤ 1) :
    graphLogVolume ((M.submatrix Sum.inr Sum.inr) -
      (M.submatrix Sum.inr Sum.inl) * K⁻¹ * (M.submatrix Sum.inl Sum.inr)) ≤
      3 * graphLogVolume M + (s : ℝ) * Real.log 2 := by
  have hB := rectangular_embedding_graph_volume_le
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s) M
  have hC := rectangular_embedding_graph_volume_le
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s) M
  have hD := rectangular_embedding_graph_volume_le
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s) M
  rw [rectangularGraphLogVolume_square_eq] at hB hC hD
  rw [rectangularGraphLogVolume_square_eq] at hD
  change rectangularGraphLogVolume (M.submatrix Sum.inl Sum.inr) ≤ graphLogVolume M at hB
  change rectangularGraphLogVolume (M.submatrix Sum.inr Sum.inl) ≤ graphLogVolume M at hC
  change graphLogVolume (M.submatrix Sum.inr Sum.inr) ≤ graphLogVolume M at hD
  have h := schur_correction_graph_volume hrs K (M.submatrix Sum.inl Sum.inr)
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr) hInverse
  linarith

theorem half_schur_correction_operator_norm {r s : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (K : Matrix (Fin r) (Fin r) ℂ) (hInverse : ‖K⁻¹‖ ≤ 1) :
    ‖(M.submatrix Sum.inr Sum.inr) -
      (M.submatrix Sum.inr Sum.inl) * K⁻¹ * (M.submatrix Sum.inl Sum.inr)‖ ≤
      ‖M‖ + ‖M‖ ^ 2 := by
  have hB := matrix_submatrix_embedding_operator_norm_le
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s) M
  have hC := matrix_submatrix_embedding_operator_norm_le
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin s) M
  have hD := matrix_submatrix_embedding_operator_norm_le
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s)
    (Function.Embedding.inr : Fin s ↪ Fin r ⊕ Fin s) M
  change ‖M.submatrix Sum.inl Sum.inr‖ ≤ ‖M‖ at hB
  change ‖M.submatrix Sum.inr Sum.inl‖ ≤ ‖M‖ at hC
  change ‖M.submatrix Sum.inr Sum.inr‖ ≤ ‖M‖ at hD
  have h := schur_deformation_norm_bound K (M.submatrix Sum.inl Sum.inr)
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)
  have hProduct := mul_le_mul (mul_le_mul hC hInverse (norm_nonneg _) (norm_nonneg _))
    hB (norm_nonneg _) (by positivity : 0 ≤ ‖M‖ * 1)
  nlinarith

end PeriodicBands
