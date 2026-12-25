module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # A real positive contraction in its actual orthonormal eigenbasis -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def realMatrixQuadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) H x⟫

theorem real_positive_contraction_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) (i : ι) :
    hH.isHermitian.eigenvalues i ∈ Set.Icc 0 1 := by
  let b := hH.isHermitian.eigenvectorBasis
  have hSelf : (b i : ι → ℝ) ⬝ᵥ (b i : ι → ℝ) = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using b.inner_eq_one i
  have hNon := hIH.dotProduct_mulVec_nonneg (b i : ι → ℝ)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hH.isHermitian.mulVec_eigenvectorBasis] at hNon
  dsimp only [b] at hNon hSelf
  simp only [star_trivial, dotProduct_sub, dotProduct_smul, hSelf, smul_eq_mul, mul_one] at hNon
  exact ⟨hH.eigenvalues_nonneg i, by linarith⟩

theorem real_eigenbasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) H (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
  change WithLp.toLp 2 (H *ᵥ (hH.eigenvectorBasis i : ι → ℝ)) = _
  rw [hH.mulVec_eigenvectorBasis]
  rfl

theorem real_quadratic_in_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (y : ι → ℝ) :
    realMatrixQuadratic H (∑ i, y i • hH.eigenvectorBasis i) =
      ∑ i, hH.eigenvalues i * y i ^ 2 := by
  simp only [realMatrixQuadratic, map_sum, map_smul, real_eigenbasis_apply,
    inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    hH.eigenvectorBasis.inner_eq_ite]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PeriodicBands
