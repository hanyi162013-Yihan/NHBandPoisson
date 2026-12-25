module

public import PeriodicBands.SelectedRowGram
public import PeriodicBands.FiniteDiminishingReturns

/-! # The exact positive row-Gram marginal and its monotonicity -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def selectedRowQuadratic (D : Matrix ι κ ℂ) (S : Finset ι) (i : ι) : ℂ :=
  D i ⬝ᵥ ((selectedRowGram D S)⁻¹ *ᵥ star (D i))

def selectedRowGraphValue (D : Matrix ι κ ℂ) (S : Finset ι) : ℝ :=
  Real.log (selectedRowGram D S).det.re / 2

theorem selectedRowQuadratic_nonneg (D : Matrix ι κ ℂ) (S : Finset ι) (i : ι) :
    0 ≤ selectedRowQuadratic D S i := by
  simpa only [selectedRowQuadratic, star_star] using
    (selectedRowGram_posDef D S).inv.posSemidef.dotProduct_mulVec_nonneg (star (D i))

theorem selectedRowQuadratic_antitone (D : Matrix ι κ ℂ) {S T : Finset ι} (hST : S ⊆ T) (i : ι) :
    (selectedRowQuadratic D T i).re ≤ (selectedRowQuadratic D S i).re := by
  have hDiff := (selectedRowGram_inverse_antitone D hST)
  change ((selectedRowGram D S)⁻¹ - (selectedRowGram D T)⁻¹).PosSemidef at hDiff
  have h := hDiff.dotProduct_mulVec_nonneg (star (D i))
  simp only [Matrix.sub_mulVec, dotProduct_sub, star_star] at h
  have hRe := (RCLike.nonneg_iff.mp h).1
  simpa only [selectedRowQuadratic, RCLike.re_eq_complex_re, Complex.sub_re, sub_nonneg] using hRe

theorem selectedRowGram_determinant_insert (D : Matrix ι κ ℂ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    (selectedRowGram D (insert i S)).det =
      (selectedRowGram D S).det * (1 + selectedRowQuadratic D S i) := by
  rw [selectedRowGram_insert D hi, Matrix.vecMulVec_eq Unit]
  rw [Matrix.det_add_replicateCol_mul_replicateRow
    ((Matrix.isUnit_iff_isUnit_det _).mp (selectedRowGram_posDef D S).isUnit)]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply]
  rfl

theorem selectedRowGraphValue_empty (D : Matrix ι κ ℂ) : selectedRowGraphValue D ∅ = 0 := by
  simp [selectedRowGraphValue, selectedRowGram]

theorem selectedRowGraphValue_insert_marginal (D : Matrix ι κ ℂ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    selectedRowGraphValue D (insert i S) - selectedRowGraphValue D S =
      Real.log (1 + (selectedRowQuadratic D S i).re) / 2 := by
  have hPositive := (RCLike.pos_iff.mp (selectedRowGram_posDef D S).det_pos)
  have hQ := RCLike.nonneg_iff.mp (selectedRowQuadratic_nonneg D S i)
  have hReal := congrArg Complex.re (selectedRowGram_determinant_insert D hi)
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPositive hQ hReal
  rw [hPositive.2, zero_mul, sub_zero] at hReal
  unfold selectedRowGraphValue
  rw [hReal, Real.log_mul hPositive.1.ne' (by linarith : 1 + (selectedRowQuadratic D S i).re ≠ 0)]
  ring

theorem selectedRowGraphValue_diminishing_returns (D : Matrix ι κ ℂ) :
    FiniteDiminishingReturns (selectedRowGraphValue D) := by
  intro S T hST i hi
  have hiS : i ∉ S := fun h => hi (hST h)
  rw [selectedRowGraphValue_insert_marginal D hi, selectedRowGraphValue_insert_marginal D hiS]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.log_le_log _ (add_le_add le_rfl (selectedRowQuadratic_antitone D hST i))
  have hQ := (RCLike.nonneg_iff.mp (selectedRowQuadratic_nonneg D T i)).1
  change 0 ≤ (selectedRowQuadratic D T i).re at hQ
  linarith

end PeriodicBands
