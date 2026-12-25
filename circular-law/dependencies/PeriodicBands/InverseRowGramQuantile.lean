module

public import PeriodicBands.PositiveInverseSpectralTrace
public import PeriodicBands.EuclideanMatrixAlgebra
public import PeriodicBands.EuclideanRowRestriction
public import PeriodicBands.SquareSingularAdjoint
public import Mathlib.Analysis.Matrix.PosDef

/-! # Actual inverse row-Gram trace bounds singular-value quantiles -/

@[expose] public section
noncomputable section
open Module Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem inverse_row_gram_singular_quantile {r w : ℕ} (A : Matrix (Fin r) (Fin w) ℂ)
    (hA : (A * A.conjTranspose).PosDef) (i : Fin r) :
    ((r - i.val : ℕ) : ℝ) ≤ ((A * A.conjTranspose)⁻¹).trace.re *
      A.toEuclideanLin.adjoint.singularValues i ^ 2 := by
  let U := A.toEuclideanLin.adjoint
  let S := (A * A.conjTranspose)⁻¹ |>.toEuclideanLin
  have hGram : (A * A.conjTranspose).toEuclideanLin = U.adjoint ∘ₗ U := by
    dsimp only [U]
    rw [LinearMap.adjoint_adjoint]
    exact to_euclidean_lin_self_adjoint A
  have hLeft : S ∘ₗ (U.adjoint ∘ₗ U) = LinearMap.id := by
    rw [← hGram]
    dsimp only [S]
    rw [← to_euclidean_lin_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      to_euclidean_lin_one]
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  have hQ := positive_left_inverse_eigenvalue_quantile (U.adjoint ∘ₗ U) S
    U.isPositive_adjoint_comp_self hLeft hn i
  rw [← U.sq_singularValues_fin hn i] at hQ
  dsimp only [S] at hQ
  rw [to_euclidean_lin_trace] at hQ
  exact hQ

theorem deleted_row_inverse_gram_quantile {r w : ℕ} (M : Matrix (Fin w) (Fin w) ℂ)
    (e : Fin r ↪ Fin w) (hGram : (M.submatrix e id * (M.submatrix e id).conjTranspose).PosDef)
    (i : Fin r) :
    ((r - i.val : ℕ) : ℝ) ≤
      ((M.submatrix e id * (M.submatrix e id).conjTranspose)⁻¹).trace.re *
        M.toEuclideanLin.singularValues i ^ 2 := by
  have hInv := inverse_row_gram_singular_quantile (M.submatrix e id) hGram i
  have hSV := row_restriction_adjoint_singular_values_le e M i
  rw [square_singular_values_adjoint] at hSV
  have hTraceNonneg : 0 ≤ ((M.submatrix e id * (M.submatrix e id).conjTranspose)⁻¹).trace.re := by
    have h := hGram.inv.posSemidef.trace_nonneg
    exact (RCLike.nonneg_iff.mp h).1
  exact hInv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((M.submatrix e id).toEuclideanLin.adjoint.singularValues_nonneg _) hSV 2) hTraceNonneg)

end PeriodicBands
