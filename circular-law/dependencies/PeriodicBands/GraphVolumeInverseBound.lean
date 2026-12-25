module

public import PeriodicBands.GraphVolumeMinorBounds
public import PeriodicBands.RectangularOperatorEnergy

/-! # Quantitative inverse and lower-image bounds from determinant and graph volume

The sufficient factor n comes from bounding each cofactor separately.
Its logarithm is absorbed in the later dimension cost; no singular-value
decomposition or unproved smallest-singular-value estimate is used.
-/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem square_operator_le_dimension_mul_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ (n : ℝ) * K := by
  apply (rectangular_l2_operator_le_sqrt_energy A).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  have hSum : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ ∑ _i : Fin n, ∑ _j : Fin n, K ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
  have hConst : (∑ _i : Fin n, ∑ _j : Fin n, K ^ 2) = ((n : ℝ) * K) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hSum.trans_eq hConst

theorem matrix_operator_le_dimension_mul_gramVolume {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ≤ (n : ℝ) * gramVolume A :=
  square_operator_le_dimension_mul_entry_bound A (gramVolume_nonneg A) (matrix_entry_norm_le_gramVolume A)

theorem adjugate_operator_le_dimension_mul_gramVolume {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.adjugate‖ ≤ (n : ℝ) * gramVolume A :=
  square_operator_le_dimension_mul_entry_bound A.adjugate (gramVolume_nonneg A) (adjugate_entry_norm_le_gramVolume A)

theorem inverse_entry_norm_le_gramVolume_div_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A⁻¹ i j‖ ≤ gramVolume A / ‖A.det‖ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  rw [div_eq_mul_inv, mul_comm (gramVolume A)]
  exact mul_le_mul_of_nonneg_left (adjugate_entry_norm_le_gramVolume A i j) (inv_nonneg.mpr (norm_nonneg _))

theorem inverse_operator_le_dimension_mul_gramVolume_div_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A⁻¹‖ ≤ (n : ℝ) * gramVolume A / ‖A.det‖ := by
  have h := square_operator_le_dimension_mul_entry_bound A⁻¹
    (div_nonneg (gramVolume_nonneg A) (norm_nonneg _)) (inverse_entry_norm_le_gramVolume_div_det A)
  simpa only [mul_div_assoc] using h

theorem determinant_mul_vector_norm_le_graph_image {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖A.det‖ * ‖x‖ ≤ ((n : ℝ) * gramVolume A) * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ := by
  have hRestore : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x) = A.det • x := by
    change WithLp.toLp 2 (A.adjugate *ᵥ (A *ᵥ (x : Fin n → ℂ))) = _
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  calc
    ‖A.det‖ * ‖x‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x)‖ := by rw [hRestore, norm_smul]
    _ ≤ ‖A.adjugate‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.adjugate).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (adjugate_operator_le_dimension_mul_gramVolume A) (norm_nonneg _)

theorem matrix_lower_image_from_graph_volume {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (‖A.det‖ / ((n : ℝ) * gramVolume A)) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ := by
  have hDen : 0 < (n : ℝ) * gramVolume A := mul_pos (by exact_mod_cast hn) (gramVolume_pos A)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hDen).mpr
  simpa only [mul_comm] using determinant_mul_vector_norm_le_graph_image A x

end PeriodicBands
