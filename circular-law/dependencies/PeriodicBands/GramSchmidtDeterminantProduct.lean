module

public import PeriodicBands.GramSchmidtResidualProjection

/-! # The actual square-frame determinant is the product of chronological residual norms -/

@[expose] public section
noncomputable section
open Module InnerProductSpace
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem gramSchmidt_inner_original {n : ℕ} (v : Fin n → E) (i : Fin n) :
    inner ℂ (gramSchmidt ℂ v i) (v i) = ((‖gramSchmidt ℂ v i‖ ^ 2 : ℝ) : ℂ) := by
  have h := (pastVectorSpan v i).inner_left_of_mem_orthogonal
    (gramSchmidt_removed_part_mem_past v i) (gramSchmidt_mem_past_orthogonal v i)
  rw [inner_sub_right, inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow]
  exact sub_eq_zero.mp h

theorem gramSchmidtNormed_inner_original {n : ℕ} (v : Fin n → E) (i : Fin n)
    (hi : gramSchmidt ℂ v i ≠ 0) :
    inner ℂ (gramSchmidtNormed ℂ v i) (v i) = ((‖gramSchmidt ℂ v i‖ : ℝ) : ℂ) := by
  have hNorm : ((‖gramSchmidt ℂ v i‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
  simp [gramSchmidtNormed, inner_smul_left, gramSchmidt_inner_original, Complex.ofReal_pow,
    pow_two, ← mul_assoc, hNorm]

theorem orthonormal_basis_det_residual_product {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ E) (v : Fin n → E) (hv : LinearIndependent ℂ v) :
    ‖b.toBasis.det v‖ = ∏ i, ‖gramSchmidt ℂ v i‖ := by
  have hDim : finrank ℂ E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  let g := gramSchmidtOrthonormalBasis hDim v
  have hChange : b.toBasis.det v = b.toBasis.det g * g.toBasis.det v := by
    have h := congrArg (fun φ : AlternatingMap ℂ E ℂ (Fin n) => φ v)
      (b.toBasis.det.eq_smul_basis_det g.toBasis)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  have hGram : g.toBasis.det v = ∏ i, inner ℂ (g i) (v i) := gramSchmidtOrthonormalBasis_det hDim v
  rw [hChange, norm_mul, b.det_to_matrix_orthonormalBasis g, one_mul, hGram, norm_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hNormed : gramSchmidtNormed ℂ v i ≠ 0 := by
    intro hZero
    have hUnit := gramSchmidtNormed_unit_length i hv
    rw [hZero, norm_zero] at hUnit
    norm_num at hUnit
  rw [show g i = gramSchmidtNormed ℂ v i from gramSchmidtOrthonormalBasis_apply hDim hNormed,
    gramSchmidtNormed_inner_original v i (gramSchmidt_ne_zero i hv), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

end PeriodicBands
