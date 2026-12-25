module

public import NHBandPoisson.GroupedPowerCovarianceSupport
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Conditioning on a limiting covariance leaves the Gaussian power
vectors from different spectral ranks independent. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix

namespace NHBandPoisson

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem iIndepFun_groupedPowerGaussian (g : I → G) (K : GaussianCovarianceCone I)
    (hK : K ∈ covarianceSeparatingGroups g) :
    iIndepFun (fun a (x : EuclideanSpace ℝ I) (i : {i : I // g i = a}) ↦ x i.val)
      (multivariateGaussian (0 : EuclideanSpace ℝ I) K.val) := by
  let V := EuclideanSpace ℝ I
  let μ : Measure V := multivariateGaussian 0 K.val
  let F : V →ₗ[ℝ] ((a : G) → {i : I // g i = a} → ℝ) :=
    { toFun := fun x _ i ↦ x i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := F.toContinuousLinearMap
  have hG : HasGaussianLaw (fun (x : V) (a : G) (i : {i : I // g i = a}) ↦ x i.val) μ :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable L L.continuous.measurable
  apply hG.iIndepFun_of_covariance_eval
  intro a b hab i j
  change cov[(fun x : V ↦ x i.val), (fun x : V ↦ x j.val); multivariateGaussian 0 K.val] = 0
  rw [covariance_eval_multivariateGaussian K.property]
  exact hK i.val j.val (by simpa only [i.property, j.property] using hab)

end NHBandPoisson
