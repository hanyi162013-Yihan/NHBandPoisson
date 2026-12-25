module

public import NHBandPoisson.DisjointPowerMomentReadout
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The diagonal Gaussian for separate spectral ranks is a product
of univariate Gaussian laws with explicitly determined variances. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace NHBandPoisson

def sphericalPowerMomentVariance (j : ℕ) : ℝ :=
  sphericalPowerMomentCovariance (fun _ : Unit ↦ j) () ()

def sitePowerMomentGaussianLaw (j : ℕ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (sphericalPowerMomentVariance j).toNNReal, inferInstance⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem map_disjointPowerMomentGaussianLaw (p : I → ℕ) :
    (zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance p).val).map
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)) :
          EuclideanSpace ℝ I → (I → ℝ)) =
      ⟨Measure.pi (fun i ↦ (sitePowerMomentGaussianLaw (p i) : Measure ℝ)), inferInstance⟩ := by
  let V := EuclideanSpace ℝ I
  let S := disjointPowerMomentCovariance p
  let μ : Measure V := multivariateGaussian 0 S.val
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)
  have hG : HasGaussianLaw (fun x : V ↦ (x ·)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_equiv E
  have hInd : iIndepFun (fun i (x : V) ↦ x i) μ := by
    apply hG.iIndepFun_of_covariance_eq_zero
    intro i j hij
    change cov[(fun x : V ↦ x i), (fun x : V ↦ x j); multivariateGaussian 0 S.val] = 0
    rw [covariance_eval_multivariateGaussian S.property, disjointPowerMomentCovariance_apply, ite_eq_right hij]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x : V ↦ (x ·)) = _
  rw [hInd.map_fun_eq_pi_map fun i ↦ (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.aemeasurable]
  congr 1
  funext i
  have h := (measurePreserving_eval_multivariateGaussian (μ := (0 : V)) S.property (i := i)).map_eq
  change μ.map (fun x : V ↦ x i) = gaussianReal 0 (sphericalPowerMomentVariance (p i)).toNNReal
  rw [h, disjointPowerMomentCovariance_apply, ite_eq_left (rfl : i = i)]
  rfl

end NHBandPoisson
