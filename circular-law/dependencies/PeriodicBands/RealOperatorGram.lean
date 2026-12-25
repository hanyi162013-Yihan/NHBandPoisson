module

public import PeriodicBands.GaussianPositiveQuadraticLaplace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The actual real input Gram matrix of a Hilbert-valued linear operator -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def realOperatorGram (B : EuclideanSpace ℝ ι →L[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => ⟪B (EuclideanSpace.basisFun ι ℝ i), B (EuclideanSpace.basisFun ι ℝ j)⟫

theorem real_operator_coordinate_expansion (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (x : EuclideanSpace ℝ ι) :
    B x = ∑ i, x i • B (EuclideanSpace.basisFun ι ℝ i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]

theorem real_operator_gram_energy (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (x : EuclideanSpace ℝ ι) :
    realMatrixQuadratic (realOperatorGram B) x = ‖B x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (B x), real_operator_coordinate_expansion B x]
  simp only [realMatrixQuadratic, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ((realOperatorGram B) *ᵥ (x : ι → ℝ)) ⬝ᵥ (x : ι → ℝ) = _
  simp only [dotProduct, Matrix.mulVec, realOperatorGram,
    inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_comm (B (EuclideanSpace.basisFun ι ℝ i)) (B (EuclideanSpace.basisFun ι ℝ j))]
  ring

theorem real_operator_gram_posSemidef (B : EuclideanSpace ℝ ι →L[ℝ] E) :
    (realOperatorGram B).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, realOperatorGram, real_inner_comm]
  · intro x
    have h := real_operator_gram_energy B (WithLp.toLp 2 x)
    rw [realMatrixQuadratic, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp] at h
    calc
      0 ≤ ‖B (WithLp.toLp 2 x)‖ ^ 2 := sq_nonneg _
      _ = star x ⬝ᵥ (realOperatorGram B *ᵥ x) := by
        simpa only [star_trivial, dotProduct_comm] using h.symm

theorem real_operator_gram_trace (B : EuclideanSpace ℝ ι →L[ℝ] E) :
    (realOperatorGram B).trace = ∑ i, ‖B (EuclideanSpace.basisFun ι ℝ i)‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, realOperatorGram, real_inner_self_eq_norm_sq]

end PeriodicBands
