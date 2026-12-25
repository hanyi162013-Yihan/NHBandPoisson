module

public import NHBandPoisson.UnitComplexGramMarginal
public import NHBandPoisson.ComplexGaussianProjectionRowsLaw
public import NHBandPoisson.EuclideanGaussianReindex

/-! The complex marginal of each unit-diagonal Gram coordinate is circular Gaussian,
including when the full Gram is singular. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2600000 in
theorem map_stdGaussian_complexCoordinate_eq_circularGaussian
    (K : GaussianCovarianceCone (I × Fin 2)) (hK : K ∈ unitGramCovariances I) (j : I) :
    (stdGaussian (EuclideanSpace ℝ (I × Fin 2))).map
      (fun z ↦ complexValuesOfEuclidean (sampleGaussianAtCovariance (K, z)) j) =
      circularGaussian (1 / 2) := by
  let P := euclideanCoordinateReadout (Prod.mk j : Fin 2 → I × Fin 2)
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ Real.sqrt (1 / 2))
  let F (x : EuclideanSpace ℝ (Fin 2)) := Complex.mk (x 0) (x 1)
  let S (z : EuclideanSpace ℝ (I × Fin 2)) := sampleGaussianAtCovariance (K, z)
  have hF : Measurable F := Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurable
  have hS : Measurable S :=
    continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
  have hP : (multivariateGaussian 0 K.val).map P =
      multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [(measurePreserving_euclideanCoordinateReadout_multivariateGaussian
      (Prod.mk j : Fin 2 → I × Fin 2) 0 K.property).map_eq,
      map_zero, submatrix_unitGramCovariances_eq_half_one hK j]
  have hC : C * Cᴴ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold C
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext b d
    by_cases h : b = d <;> simp [h, ← sq]
  have hEq : (F ∘ rectangularEuclideanLinear C) ∘ WithLp.toLp 2 = realPairAsCircular (1 / 2) := by
    funext x
    have hL (b : Fin 2) : rectangularEuclideanLinear C (WithLp.toLp 2 x) b =
        Real.sqrt (1 / 2) * x b := by
      change (C *ᵥ x) b = _
      simp [C, Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]
    simp only [comp_apply, F, hL, realPairAsCircular]
    norm_num
  change (stdGaussian (EuclideanSpace ℝ (I × Fin 2))).map ((F ∘ P) ∘ S) = _
  rw [← Measure.map_map (hF.comp P.continuous.measurable) hS, map_stdGaussian_sampleGaussianAtCovariance,
    ← Measure.map_map hF P.continuous.measurable, hP, ← hC, ← map_stdGaussian_rectangularEuclideanLinear,
    Measure.map_map hF (rectangularEuclideanLinear C).continuous.measurable, ← map_pi_eq_stdGaussian,
    Measure.map_map (hF.comp (rectangularEuclideanLinear C).continuous.measurable)
      (PiLp.continuous_toLp 2 _).measurable, hEq]
  exact (measurePreserving_realPairAsCircular (1 / 2)).map_eq

end NHBandPoisson
