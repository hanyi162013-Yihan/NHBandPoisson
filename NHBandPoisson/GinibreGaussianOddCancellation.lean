module

public import NHBandPoisson.GaussianCovarianceConvexComparison

/-! The odd part of a local tilt integrates to zero under a centered Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

theorem map_neg_multivariateGaussian_zero {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian (0:E) S).map (fun x ↦ -x)=multivariateGaussian (0:E) S := by
  let μ := multivariateGaussian (0:E) S
  have hNeg : Measurable (fun x : E ↦ -x) := continuous_neg.measurable
  apply Measure.ext_of_charFun
  funext y
  change charFun (μ.map fun x ↦ -x) y=charFun μ y
  have he : charFun (μ.map fun x ↦ -x) y = charFun μ (-y) := by
    have heM : Measurable (fun x : E ↦ Complex.exp ((⟪x,y⟫_ℝ:ℂ)*Complex.I)) := by
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).measurable
    rw [charFun_apply,charFun_apply,integral_map hNeg.aemeasurable heM.aestronglyMeasurable]
    simp only [inner_neg_left,inner_neg_right]
  rw [he,show charFun μ (-y)=_ from charFun_multivariateGaussian hS (-y),
    show charFun μ y=_ from charFun_multivariateGaussian hS y]
  simp [Matrix.mulVec_neg,dotProduct_neg,neg_dotProduct]

theorem integral_odd_multivariateGaussian_zero_eq_zero {S : Matrix I I ℝ} (hS : S.PosSemidef)
    {f : E → ℝ} (hF : Measurable f) (hOdd : ∀ x, f (-x)= -f x) :
    (∫ x, f x ∂multivariateGaussian (0:E) S)=0 := by
  let μ := multivariateGaussian (0:E) S
  have hNeg : Measurable (fun x : E ↦ -x) := continuous_neg.measurable
  have h := integral_map (μ:=μ) hNeg.aemeasurable hF.aestronglyMeasurable
  rw [show μ.map (fun x ↦ -x)=μ from map_neg_multivariateGaussian_zero hS] at h
  simp only [hOdd,integral_neg] at h
  change (∫ x, f x ∂μ)=0
  linarith only [h]

end NHBandPoisson
