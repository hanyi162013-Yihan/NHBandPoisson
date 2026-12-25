module

public import PeriodicBands.SingularSpectralNormBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A positive least singular value gives an actual inverse and its norm

The nonsingular inverse is related to the true matrix product. No
invertibility or inverse-norm premise is left separate from the singular
value bound used in the probabilistic estimates.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem isUnit_of_least_singular_lower {w : ℕ} (hw : 0 < w) (A : Matrix (Fin w) (Fin w) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (hA : τ ≤ matrixSingularValues A (w - 1)) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hImage : A.toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 := by
    change WithLp.toLp 2 (A *ᵥ (x - y)) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
    rfl
  have h := (mul_le_mul_of_nonneg_right hA (norm_nonneg (WithLp.toLp 2 (x - y)))).trans
    (least_singular_image_lower hw A (WithLp.toLp 2 (x - y)))
  rw [hImage, norm_zero] at h
  have hNorm : ‖WithLp.toLp 2 (x - y)‖ = 0 := by nlinarith [norm_nonneg (WithLp.toLp 2 (x - y))]
  have hZero := norm_eq_zero.mp hNorm
  have hDiff : x - y = 0 := congrArg WithLp.ofLp hZero
  exact sub_eq_zero.mp hDiff

theorem inverse_operator_norm_of_least_singular_lower {w : ℕ} (hw : 0 < w)
    (A : Matrix (Fin w) (Fin w) ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hA : τ ≤ matrixSingularValues A (w - 1)) : ‖A⁻¹‖ ≤ 1 / τ := by
  have hUnit := isUnit_of_least_singular_lower hw A hτ hA
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  have hProduct := Matrix.mul_nonsing_inv A hDet
  have hCompose (x : EuclideanSpace ℂ (Fin w)) :
      A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
    have h := congrArg (fun B : Matrix (Fin w) (Fin w) ℂ => B.toEuclideanLin x) hProduct
    rw [to_euclidean_lin_mul, to_euclidean_lin_one] at h
    exact h
  let T := A⁻¹.toEuclideanLin.toContinuousLinearMap
  change ‖T‖ ≤ 1 / τ
  apply T.opNorm_le_bound (by positivity)
  intro x
  have h := (mul_le_mul_of_nonneg_right hA (norm_nonneg (A⁻¹.toEuclideanLin x))).trans
    (least_singular_image_lower hw A (A⁻¹.toEuclideanLin x))
  rw [hCompose] at h
  change ‖A⁻¹.toEuclideanLin x‖ ≤ 1 / τ * ‖x‖
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using h)

end PeriodicBands
