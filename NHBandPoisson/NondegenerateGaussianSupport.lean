module

public import NHBandPoisson.GaussianCovarianceReadout
public import Mathlib.Analysis.Matrix.PosDef

/-! A positive definite covariance gives positive Gaussian mass to every
nonempty open subset of the mark space. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem isOpenPosMeasure_gaussianReal_of_var_ne_zero (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal a v).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne hZero ↦ ?_⟩
  exact hU.measure_ne_zero volume hUne (gaussianReal_absolutelyContinuous' a hv hZero)

theorem isOpenPosMeasure_stdGaussian_euclideanSpace :
    (stdGaussian (EuclideanSpace ℝ I)).IsOpenPosMeasure := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let : (gaussianReal 0 (1 : ℝ≥0)).IsOpenPosMeasure :=
    isOpenPosMeasure_gaussianReal_of_var_ne_zero 0 one_ne_zero
  let : μ.IsOpenPosMeasure := by dsimp [μ]; infer_instance
  rw [← map_pi_eq_stdGaussian]
  exact (show Continuous (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) by fun_prop).isOpenPosMeasure_map
    (fun y ↦ ⟨ofLp y, rfl⟩)

theorem surjective_sampleGaussianAtCovariance {K : GaussianCovarianceCone I} (hK : K.val.PosDef) :
    Surjective (fun z ↦ sampleGaussianAtCovariance (K, z)) := by
  have hS := (CFC.isUnit_sqrt_iff K.val K.property.nonneg).mpr hK.isUnit
  intro y
  obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hS) (ofLp y)
  refine ⟨toLp 2 x, ?_⟩
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K.val) (toLp 2 x) = _
  rw [Matrix.toEuclideanCLM_toLp, show (CFC.sqrt K.val) *ᵥ x = ofLp y from hx]

theorem isOpenPosMeasure_multivariateGaussian_zero_of_posDef {K : GaussianCovarianceCone I}
    (hK : K.val.PosDef) : (multivariateGaussian (0 : EuclideanSpace ℝ I) K.val).IsOpenPosMeasure := by
  let : (stdGaussian (EuclideanSpace ℝ I)).IsOpenPosMeasure := isOpenPosMeasure_stdGaussian_euclideanSpace
  rw [← map_stdGaussian_sampleGaussianAtCovariance K]
  exact (continuous_sampleGaussianAtCovariance.comp (continuous_const.prodMk continuous_id)).isOpenPosMeasure_map
    (surjective_sampleGaussianAtCovariance hK)

end NHBandPoisson
