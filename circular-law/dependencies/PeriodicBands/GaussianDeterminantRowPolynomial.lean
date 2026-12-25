module

public import PeriodicBands.GaussianBlockPolynomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # An arbitrary affine Gaussian determinant is a polynomial in independent row groups -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

def gaussianDeterminantRowCoefficients {N : ℕ} (b c : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : Option (Fin N) → ℂ
  | none => b i (σ i)
  | some j => if j = σ i then c i j else 0

def gaussianDeterminantRowPolynomial {N : ℕ} (b c : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → EuclideanSpace ℝ (Fin N)) → ℂ :=
  gaussianBlockPolynomial (fun _ : Fin N => N) Finset.univ
    (fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign σ : ℤ) : ℂ)) (gaussianDeterminantRowCoefficients b c)

theorem gaussian_determinant_row_feature {N : ℕ} (b c : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    (∑ j, gaussianDeterminantRowCoefficients b c σ i j * gaussianAffineFeature j x) =
      b i (σ i) + c i (σ i) * (x (σ i) : ℂ) := by
  classical
  rw [Fintype.sum_option]
  simp only [gaussianDeterminantRowCoefficients, gaussianAffineFeature, mul_one]
  simp [ite_mul]

theorem gaussian_determinant_row_polynomial_eq_det {N : ℕ} (b c : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin N)) :
    gaussianDeterminantRowPolynomial b c x = Matrix.det (fun i j => b i j + c i j * (x i j : ℂ)) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  unfold gaussianDeterminantRowPolynomial gaussianBlockPolynomial finiteBlockPolynomial blockLinearCombination
  simp_rw [gaussian_determinant_row_feature]
  rfl

end PeriodicBands
