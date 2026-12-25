module

public import NHBandPoisson.WeightedGaussianSums

/-! The exponential of the shifted centered Gaussian log correction
has the positive pressure factor as its mean. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

theorem integral_exp_crossoverShiftedGaussianLog (σ : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (b : ℝ) :
    (∫ z : ℝ, Real.exp z ∂((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ -Real.sqrt τ*x-b) : Measure ℝ)) =
      Real.exp (-b+τ*(σ:ℝ)/2) := by
  let g (x : ℝ) := -Real.sqrt τ*x-b
  have hg : Measurable g := (measurable_const.mul measurable_id).sub_const _
  rw [ProbabilityMeasure.toMeasure_map, integral_map hg.aemeasurable Real.continuous_exp.aestronglyMeasurable]
  change (∫ x : ℝ, Real.exp (g x) ∂gaussianReal 0 σ) = _
  have he (x : ℝ) : Real.exp (g x) = Real.exp (-b)*Real.exp ((-Real.sqrt τ)*x) := by
    rw [← Real.exp_add]
    congr 1
    unfold g
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := σ)) (-Real.sqrt τ)
  change (∫ x : ℝ, Real.exp ((-Real.sqrt τ)*x) ∂gaussianReal 0 σ) = _ at h
  rw [h, ← Real.exp_add, zero_mul, zero_add, neg_sq, Real.sq_sqrt hτ]
  congr 1
  ring

end NHBandPoisson
