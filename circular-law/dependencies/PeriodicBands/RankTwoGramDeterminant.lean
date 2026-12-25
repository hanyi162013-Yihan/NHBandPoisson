module

public import PeriodicBands.RankTwoDeterminant
public import PeriodicBands.ComplexGaussianFullRank

/-! # The two-rank compressed Gram determinant is a nonnegative scalar expression -/

@[expose] public section
noncomputable section
open Matrix InnerProductSpace
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem euclidean_inner_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (fun i => star (u i)) ⬝ᵥ (fun i => v i) = inner ℂ u v := by
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem two_outer_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) :
    (1 - Matrix.vecMulVec (fun i => u i) (fun i => star (u i)) +
      Matrix.vecMulVec (fun i => v i) (fun i => star (v i))).det =
        ((1 - ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) + ‖inner ℂ u v‖ ^ 2 : ℝ) := by
  rw [det_one_sub_outer_add_outer]
  simp only [euclidean_inner_dotProduct, inner_self_eq_norm_sq_to_K]
  have hCross : inner ℂ u v * inner ℂ v u = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v u]
    change inner ℂ u v * star (inner ℂ u v) = _
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hCross]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

theorem two_outer_gram_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) :
    (1 - Matrix.vecMulVec (fun i => u i) (fun i => star (u i)) +
      Matrix.vecMulVec (fun i => v i) (fun i => star (v i))).det.re =
        (1 - ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) + ‖inner ℂ u v‖ ^ 2 := by
  rw [two_outer_gram_det, Complex.ofReal_re]

end PeriodicBands
