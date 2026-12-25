module

public import NHBandPoisson.GaussianQuadraticEigenvalueLaplace

/-! The Gaussian quadratic Laplace factor is the reciprocal square root
of a determinant, including singular positive semidefinite forms. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Unitary
open scoped Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1700000 in
theorem det_one_add_two_smul_eq_eigenvalue_product {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    (1 + (2 : ℝ) • A).det = ∏ j, (1 + 2 * hA.eigenvalues j) := by
  let d := hA.eigenvalues
  let D := Matrix.diagonal (fun j ↦ 1 + 2 * d j)
  let U := hA.eigenvectorUnitary
  let T := conjStarAlgAut ℝ (Matrix I I ℝ) U
  have hD : D = 1 + (2 : ℝ) • Matrix.diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [D, Matrix.diagonal_apply, Matrix.one_apply, h]
  have hSpec : T (Matrix.diagonal d) = A := by
    exact hA.spectral_theorem.symm
  have hT : T D = 1 + (2 : ℝ) • A := by rw [hD, map_add, map_one, map_smul, hSpec]
  rw [← hT]
  change (conjStarAlgAut ℝ (Matrix I I ℝ) U D).det = _
  rw [conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have hUnit : (U : Matrix I I ℝ).det * (star (U : Matrix I I ℝ)).det = 1 := by
    rw [← Matrix.det_mul, U.property.2, Matrix.det_one]
  calc
    _ = ((U : Matrix I I ℝ).det * (star (U : Matrix I I ℝ)).det) * D.det := by ring
    _ = _ := by
      rw [hUnit, one_mul]
      exact Matrix.det_diagonal

theorem integral_stdGaussian_exp_neg_quadratic {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (∫ x : EuclideanSpace ℝ I, Real.exp (-(x ⬝ᵥ A *ᵥ x)) ∂stdGaussian (EuclideanSpace ℝ I)) =
      (Real.sqrt ((1 + (2 : ℝ) • A).det))⁻¹ := by
  rw [integral_stdGaussian_exp_neg_quadratic_eq_eigenvalue_product hA,
    det_one_add_two_smul_eq_eigenvalue_product hA.isHermitian,
    Real.sqrt_prod _ (fun j _ ↦ add_nonneg zero_le_one (mul_nonneg (by norm_num) (hA.eigenvalues_nonneg j))),
    Finset.prod_inv_distrib]

end NHBandPoisson
