module

public import NHBandPoisson.GaussianQuadraticDeterminantLaplace
public import NHBandPoisson.ComplexGaussianSquaredMarkLaw
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The Laplace transform of a finite Gaussian squared-modulus vector
has an explicit determinant factor for every positive semidefinite
covariance, including the realification of a singular complex Gram matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def squaredComplexGaussianTiltMatrix (K : GaussianCovarianceCone (I × Fin 2))
    (s : I → ℝ≥0) : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  (CFC.sqrt K.val)ᴴ * Matrix.diagonal (fun p ↦ (s p.1 : ℝ)) * CFC.sqrt K.val

theorem posSemidef_squaredComplexGaussianTiltMatrix (K : GaussianCovarianceCone (I × Fin 2))
    (s : I → ℝ≥0) : (squaredComplexGaussianTiltMatrix K s).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr fun p : I × Fin 2 ↦ (s p.1).coe_nonneg).conjTranspose_mul_mul_same
    (CFC.sqrt K.val)

def squaredComplexGaussianLaplaceFactor (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) : ℝ :=
  (Real.sqrt ((1 + (2 : ℝ) • squaredComplexGaussianTiltMatrix K s).det))⁻¹

theorem squaredComplexGaussianLaplaceFactor_eq_covariance_det
    (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) :
    squaredComplexGaussianLaplaceFactor K s =
      (Real.sqrt ((1 + (2 : ℝ) • (Matrix.diagonal (fun p : I × Fin 2 ↦ (s p.1 : ℝ)) * K.val)).det))⁻¹ := by
  let A := CFC.sqrt K.val
  let D := Matrix.diagonal (fun p : I × Fin 2 ↦ (s p.1 : ℝ))
  have hA : Aᴴ = A := (CFC.sqrt_nonneg K.val).isSelfAdjoint
  have hRoot : A * A = K.val := CFC.sqrt_mul_sqrt_self _ K.property.nonneg
  unfold squaredComplexGaussianLaplaceFactor
  change (Real.sqrt ((1 + (2 : ℝ) • (Aᴴ * D * A)).det))⁻¹ =
    (Real.sqrt ((1 + (2 : ℝ) • (D * K.val)).det))⁻¹
  congr 2
  rw [hA]
  calc
    _ = (1 + ((2 : ℝ) • A) * (D * A)).det := by
      rw [smul_mul_assoc, Matrix.mul_assoc]
    _ = (1 + (D * A) * ((2 : ℝ) • A)).det := Matrix.det_one_add_mul_comm _ _
    _ = _ := by rw [Matrix.mul_smul, Matrix.mul_assoc, hRoot]

theorem weightedSum_squaredComplexEuclideanCoordinates (s : I → ℝ≥0) (x : EuclideanSpace ℝ (I × Fin 2)) :
    (∑ j, (s j : ℝ) * squaredComplexEuclideanCoordinates x j) =
      x ⬝ᵥ Matrix.diagonal (fun p : I × Fin 2 ↦ (s p.1 : ℝ)) *ᵥ x := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  simp only [Matrix.mulVec_diagonal, squaredComplexEuclideanCoordinates]
  ring

theorem weightedSum_sampleGaussianAtCovariance_squaredComplexEuclideanCoordinates
    (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) (z : EuclideanSpace ℝ (I × Fin 2)) :
    (∑ j, (s j : ℝ) * squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z)) j) =
      z ⬝ᵥ squaredComplexGaussianTiltMatrix K s *ᵥ z := by
  rw [weightedSum_squaredComplexEuclideanCoordinates]
  let A := CFC.sqrt K.val
  let D := Matrix.diagonal (fun p : I × Fin 2 ↦ (s p.1 : ℝ))
  have hSample : (sampleGaussianAtCovariance (K, z)).ofLp = A *ᵥ z.ofLp := Matrix.ofLp_toEuclideanCLM _ _
  change (sampleGaussianAtCovariance (K, z)).ofLp ⬝ᵥ (D *ᵥ (sampleGaussianAtCovariance (K, z)).ofLp) =
    z.ofLp ⬝ᵥ (Aᴴ * D * A) *ᵥ z.ofLp
  rw [hSample, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.vecMul_vecMul]

theorem integral_stdGaussian_squaredComplexGaussian_exp
    (K : GaussianCovarianceCone (I × Fin 2)) (s : I → ℝ≥0) :
    (∫ z : EuclideanSpace ℝ (I × Fin 2),
      Real.exp (-(∑ j, (s j : ℝ) * squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z)) j))
      ∂stdGaussian (EuclideanSpace ℝ (I × Fin 2))) = squaredComplexGaussianLaplaceFactor K s := by
  simp_rw [weightedSum_sampleGaussianAtCovariance_squaredComplexEuclideanCoordinates]
  exact integral_stdGaussian_exp_neg_quadratic (posSemidef_squaredComplexGaussianTiltMatrix K s)

end NHBandPoisson
