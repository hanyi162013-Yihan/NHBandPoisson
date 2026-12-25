module

public import PeriodicBands.RightInverseGramBound
public import PeriodicBands.ChronologicalUnitUpdate

/-! # A concrete right inverse built from separated unit row normals -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped BigOperators ComplexOrder ComplexInnerProductSpace Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def biorthogonalRightInverse (A : Matrix ι κ ℂ) (v : ι → EuclideanSpace ℂ κ) : Matrix κ ι ℂ :=
  fun j i => star (v i j) / ⟪v i, WithLp.toLp 2 (A i)⟫

theorem biorthogonalRightInverse_product_entry (A : Matrix ι κ ℂ) (v : ι → EuclideanSpace ℂ κ) (i j : ι) :
    (A * biorthogonalRightInverse A v) i j =
      ⟪v j, WithLp.toLp 2 (A i)⟫ / ⟪v j, WithLp.toLp 2 (A j)⟫ := by
  simp only [Matrix.mul_apply, biorthogonalRightInverse, ← mul_div_assoc, ← Finset.sum_div]
  congr 1

theorem biorthogonalRightInverse_is_right_inverse (A : Matrix ι κ ℂ) (v : ι → EuclideanSpace ℂ κ)
    (hDiag : ∀ i, ⟪v i, WithLp.toLp 2 (A i)⟫ ≠ 0)
    (hOrth : ∀ i j, i ≠ j → ⟪v i, WithLp.toLp 2 (A j)⟫ = 0) :
    A * biorthogonalRightInverse A v = 1 := by
  ext i j
  rw [biorthogonalRightInverse_product_entry]
  by_cases hij : i = j
  · subst j
    rw [div_self (hDiag i), Matrix.one_apply_eq]
  · rw [hOrth j i (Ne.symm hij), zero_div, Matrix.one_apply_ne hij]

theorem biorthogonalRightInverse_column_energy (A : Matrix ι κ ℂ) (v : ι → EuclideanSpace ℂ κ)
    (hv : ∀ i, ‖v i‖ = 1) (i : ι) :
    (∑ j, ‖biorthogonalRightInverse A v j i‖ ^ 2) = 1 / ‖⟪v i, WithLp.toLp 2 (A i)⟫‖ ^ 2 := by
  simp only [biorthogonalRightInverse, norm_div, norm_star, div_pow]
  rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, hv i, one_pow]

theorem unit_row_normals_inverse_gram_bound (A : Matrix ι κ ℂ) (v : ι → EuclideanSpace ℂ κ)
    (hv : ∀ i, ‖v i‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hDiag : ∀ i, τ ≤ ‖⟪v i, WithLp.toLp 2 (A i)⟫‖)
    (hOrth : ∀ i j, i ≠ j → ⟪v i, WithLp.toLp 2 (A j)⟫ = 0) :
    (A * A.conjTranspose).PosDef ∧
      ((A * A.conjTranspose)⁻¹).trace.re ≤ (Fintype.card ι : ℝ) / τ ^ 2 := by
  have hNonzero : ∀ i, ⟪v i, WithLp.toLp 2 (A i)⟫ ≠ 0 := by
    intro i
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hτ (hDiag i)))
  have hRight := biorthogonalRightInverse_is_right_inverse A v hNonzero hOrth
  refine ⟨right_inverse_row_gram_posDef A _ hRight, ?_⟩
  apply (right_inverse_inverse_gram_trace_bound A _ hRight).trans
  rw [Finset.sum_comm]
  have hEach (i : ι) : (∑ j, ‖biorthogonalRightInverse A v j i‖ ^ 2) ≤ 1 / τ ^ 2 := by
    rw [biorthogonalRightInverse_column_energy A v hv i]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hτ)
      (pow_le_pow_left₀ hτ.le (hDiag i) 2)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using hSum

theorem separated_row_projections_inverse_gram_bound (A : Matrix ι κ ℂ)
    (Q : ι → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (hQ : ∀ i, IsStarProjection (Q i))
    (hRows : ∀ i j, i ≠ j → Q i (WithLp.toLp 2 (A j)) = WithLp.toLp 2 (A j))
    {τ : ℝ} (hτ : 0 < τ)
    (hDistance : ∀ i, τ ≤ ‖greedyProjectionResidual (Q i) (WithLp.toLp 2 (A i))‖) :
    (A * A.conjTranspose).PosDef ∧
      ((A * A.conjTranspose)⁻¹).trace.re ≤ (Fintype.card ι : ℝ) / τ ^ 2 := by
  let v := fun i => greedyProjectionUnitResidual (Q i) (WithLp.toLp 2 (A i))
  have hResidual : ∀ i, greedyProjectionResidual (Q i) (WithLp.toLp 2 (A i)) ≠ 0 := by
    intro i
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hτ (hDistance i)))
  apply unit_row_normals_inverse_gram_bound A v
    (fun i => greedyProjectionUnitResidual_norm _ _ (hResidual i)) hτ
  · intro i
    rw [show ⟪v i, WithLp.toLp 2 (A i)⟫ =
      ((‖greedyProjectionResidual (Q i) (WithLp.toLp 2 (A i))‖ : ℝ) : ℂ) from chronological_unit_inner_row _ (hQ i) _]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using hDistance i
  · intro i j hij
    exact greedyProjectionUnitResidual_inner_fixed _ (hQ i) _ _ (hRows i j hij)

end PeriodicBands
