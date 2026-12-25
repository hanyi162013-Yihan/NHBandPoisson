module

public import NHBandPoisson.UnitComplexGramLimitSupport
public import NHBandPoisson.ComplexGaussianSquaredMarkLaw

/-! A single squared-modulus coordinate of a unit-diagonal complex
Gaussian Gram law is exactly a standard exponential, even for singular Grams. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def selectComplexCoordinateMatrix (j : I) : Matrix (Fin 2) (I × Fin 2) ℝ :=
  fun b p ↦ if p = (j, b) then 1 else 0

theorem selectComplexCoordinateMatrix_mul (j : I) (A : Matrix (I × Fin 2) (I × Fin 2) ℝ) :
    selectComplexCoordinateMatrix j * A = A.submatrix (fun b ↦ (j, b)) id := by
  ext b p
  simp [Matrix.mul_apply, selectComplexCoordinateMatrix, Matrix.submatrix_apply, ite_mul]

theorem mul_selectComplexCoordinateMatrix_conjTranspose (j : I) (A : Matrix (Fin 2) (I × Fin 2) ℝ) :
    A * (selectComplexCoordinateMatrix j)ᴴ = A.submatrix id (fun b ↦ (j, b)) := by
  ext b c
  simp [Matrix.mul_apply, selectComplexCoordinateMatrix, Matrix.conjTranspose_apply, Matrix.submatrix_apply, mul_ite]

theorem rectangularEuclideanLinear_selectComplexCoordinateMatrix (j : I)
    (x : EuclideanSpace ℝ (I × Fin 2)) (b : Fin 2) :
    rectangularEuclideanLinear (selectComplexCoordinateMatrix j) x b = x (j, b) := by
  simp [rectangularEuclideanLinear_apply, Matrix.mulVec, dotProduct, selectComplexCoordinateMatrix, ite_mul]

theorem submatrix_unitGramCovariances_eq_half_one {K : GaussianCovarianceCone (I × Fin 2)}
    (hK : K ∈ unitGramCovariances I) (j : I) :
    K.val.submatrix (fun b : Fin 2 ↦ (j, b)) (fun b : Fin 2 ↦ (j, b)) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hReal : K.val = realCovarianceOfComplexGram (1 / 2) (complexGramFromRealCovariance K) := hK.1.1
  ext b c
  simp only [Matrix.submatrix_apply, hReal, realCovarianceOfComplexGram, hK.2 j,
    Complex.one_re, Complex.one_im, NNReal.coe_div, NNReal.coe_one, Matrix.smul_apply, smul_eq_mul]
  by_cases h : b = c <;> simp [h, Matrix.one_apply]

set_option maxHeartbeats 5200000 in
theorem map_stdGaussian_squaredComplexCoordinate_eq_exponential
    (K : GaussianCovarianceCone (I × Fin 2)) (hK : K ∈ unitGramCovariances I) (j : I) :
    (stdGaussian (EuclideanSpace ℝ (I × Fin 2))).map
      (fun z ↦ squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z)) j) =
      expMeasure 1 := by
  let P := selectComplexCoordinateMatrix j
  let A := CFC.sqrt K.val
  let B := P * A
  let c := Real.sqrt (1 / 2 : ℝ)
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ c)
  have hA : Aᴴ = A := (CFC.sqrt_nonneg K.val).isSelfAdjoint
  have hB : B * Bᴴ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (P * A) * (P * A)ᴴ = _
    rw [Matrix.conjTranspose_mul, hA, Matrix.mul_assoc, ← Matrix.mul_assoc A,
      show A * A = K.val from CFC.sqrt_mul_sqrt_self K.val K.property.nonneg,
      ← Matrix.mul_assoc, selectComplexCoordinateMatrix_mul, mul_selectComplexCoordinateMatrix_conjTranspose]
    exact submatrix_unitGramCovariances_eq_half_one hK j
  have hC : C * Cᴴ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change Matrix.diagonal (fun _ : Fin 2 ↦ c) * (Matrix.diagonal (fun _ : Fin 2 ↦ c))ᴴ = _
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext b d
    by_cases h : b = d <;> simp [h, c, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let F (x : EuclideanSpace ℝ (Fin 2)) := x 0 ^ 2 + x 1 ^ 2
  have hF : Measurable F := by
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).measurable
  have hRead (z : EuclideanSpace ℝ (I × Fin 2)) :
      F (rectangularEuclideanLinear B z) = squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z)) j := by
    have hL (b : Fin 2) : rectangularEuclideanLinear B z b = sampleGaussianAtCovariance (K, z) (j, b) := by
      change ((P * A) *ᵥ (z : (I × Fin 2) → ℝ)) b = (A *ᵥ (z : (I × Fin 2) → ℝ)) (j, b)
      rw [← Matrix.mulVec_mulVec]
      exact rectangularEuclideanLinear_selectComplexCoordinateMatrix j (sampleGaussianAtCovariance (K, z)) b
    simp only [F, squaredComplexEuclideanCoordinates, hL]
  rw [show (fun z ↦ squaredComplexEuclideanCoordinates (sampleGaussianAtCovariance (K, z)) j) =
    F ∘ rectangularEuclideanLinear B from funext fun z ↦ (hRead z).symm,
    ← Measure.map_map hF (rectangularEuclideanLinear B).continuous.measurable,
    map_stdGaussian_rectangularEuclideanLinear, hB, ← hC, ← map_stdGaussian_rectangularEuclideanLinear,
    Measure.map_map hF (rectangularEuclideanLinear C).continuous.measurable, ← map_pi_eq_stdGaussian,
    Measure.map_map (hF.comp (rectangularEuclideanLinear C).continuous.measurable) (PiLp.continuous_toLp 2 _).measurable]
  have hEq (x : Fin 2 → ℝ) : F (rectangularEuclideanLinear C (WithLp.toLp 2 x)) =
      ‖realPairAsCircular (1 / 2) x‖ ^ 2 := by
    have hL (b : Fin 2) : rectangularEuclideanLinear C (WithLp.toLp 2 x) b = c * x b := by
      change (Matrix.diagonal (fun _ : Fin 2 ↦ c) *ᵥ x) b = _
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [F, hL, realPairAsCircular, c, sq]
  have hNorm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  rw [show (F ∘ rectangularEuclideanLinear C) ∘ WithLp.toLp 2 =
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ realPairAsCircular (1 / 2) from funext hEq,
    ← Measure.map_map hNorm (measurePreserving_realPairAsCircular (1 / 2)).measurable,
    (measurePreserving_realPairAsCircular (1 / 2)).map_eq]
  simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)

end NHBandPoisson
