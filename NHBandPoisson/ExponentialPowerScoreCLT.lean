module

public import NHBandPoisson.ExponentialPowerScoreCovariance
public import NHBandPoisson.ExponentialScoreVectorCLT

/-! Joint Gaussian limit for any finite family of exponential power scores. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped Matrix Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def exponentialPowerLinearFluctuation (p : I → ℕ) (W : ℕ) (x : Fin W → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ (Real.sqrt W)⁻¹ * ∑ j, exponentialPowerScore (p i) (x j))

omit [Fintype I] in
theorem continuous_exponentialPowerLinearFluctuation (p : I → ℕ) (W : ℕ) :
    Continuous (exponentialPowerLinearFluctuation p W) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp
  apply continuous_pi
  intro i
  exact (continuous_finsetSum _ fun j _ ↦
    (continuous_exponentialPowerScore (p i)).comp (continuous_apply j)).const_mul _

def exponentialPowerLinearFluctuationLaw (p : I → ℕ) (W : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  observationLaw (unitExpSample W) (continuous_exponentialPowerLinearFluctuation p W).measurable

def sphericalPowerGaussianLaw [DecidableEq I] (p : I → ℕ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  ⟨multivariateGaussian 0 (sphericalPowerMomentCovariance p), inferInstance⟩

theorem inner_exponentialPowerLinearFluctuation (p : I → ℕ) (W : ℕ) (x : Fin W → ℝ)
    (v : EuclideanSpace ℝ I) :
    ⟪v, exponentialPowerLinearFluctuation p W x⟫ =
      (Real.sqrt W)⁻¹ * ∑ j, exponentialPowerScoreProjection p (fun i ↦ v i) (x j) :=
  inner_exponentialScoreLinearFluctuation (fun i ↦ exponentialPowerScore (p i)) W x v

theorem exponentialScoreGaussianLaw_power [DecidableEq I] (p : I → ℕ) :
    exponentialScoreGaussianLaw (fun i ↦ exponentialPowerScore (p i)) = sphericalPowerGaussianLaw p := by
  apply ProbabilityMeasure.toMeasure_injective
  change multivariateGaussian 0 (exponentialScoreCovariance (fun i ↦ exponentialPowerScore (p i))) = _
  rw [exponentialScoreCovariance_power]
  rfl

theorem hasLaw_powerGaussian_inner [DecidableEq I] (p : I → ℕ) (v : EuclideanSpace ℝ I) :
    HasLaw (fun x : EuclideanSpace ℝ I ↦ ⟪v, x⟫)
      (gaussianReal 0 (v ⬝ᵥ sphericalPowerMomentCovariance p *ᵥ v).toNNReal)
      (sphericalPowerGaussianLaw p : Measure (EuclideanSpace ℝ I)) := by
  have h := hasLaw_exponentialScoreGaussian_inner (fun i ↦ memLp_exponentialPowerScore_two (p i)) v
  rwa [exponentialScoreCovariance_power, exponentialScoreGaussianLaw_power] at h

theorem tendsto_exponentialPowerLinearFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (exponentialPowerLinearFluctuationLaw p) atTop (𝓝 (sphericalPowerGaussianLaw p)) := by
  have h := tendsto_exponentialScoreLinearFluctuationLaw (fun i ↦ exponentialPowerScore (p i))
    (fun i ↦ continuous_exponentialPowerScore (p i)) (fun i ↦ memLp_exponentialPowerScore_two (p i))
    (fun i ↦ integral_exponentialPowerScore (p i))
  rw [exponentialScoreGaussianLaw_power] at h
  exact h

end NHBandPoisson
