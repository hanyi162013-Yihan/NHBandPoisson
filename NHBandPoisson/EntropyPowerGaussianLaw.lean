module

public import NHBandPoisson.ExponentialScoreVectorCLT
public import NHBandPoisson.ExponentialEntropyVariance
public import NHBandPoisson.EntropyPowerScoreCovariance

/-! The finite score family can contain entropy and any number of
power orders. The mixed covariance has an explicit harmonic formula. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*}

def exponentialEntropyPowerScore (p : I → ℕ) : Option I → ℝ → ℝ
  | none => exponentialEntropyScore
  | some i => exponentialPowerScore (p i)

theorem continuous_exponentialEntropyPowerScore (p : I → ℕ) (i : Option I) :
    Continuous (exponentialEntropyPowerScore p i) := by
  cases i with
  | none => exact continuous_exponentialEntropyScore
  | some i => exact continuous_exponentialPowerScore (p i)

theorem memLp_exponentialEntropyPowerScore_two (p : I → ℕ) (i : Option I) :
    MemLp (exponentialEntropyPowerScore p i) 2 (expMeasure 1) := by
  cases i with
  | none => exact memLp_exponentialEntropyScore_two
  | some i => exact memLp_exponentialPowerScore_two (p i)

theorem integral_exponentialEntropyPowerScore (p : I → ℕ) (i : Option I) :
    (∫ x, exponentialEntropyPowerScore p i x ∂expMeasure 1) = 0 := by
  cases i with
  | none => exact integral_exponentialEntropyScore
  | some i => exact integral_exponentialPowerScore (p i)

def sphericalEntropyPowerCovariance (p : I → ℕ) : Matrix (Option I) (Option I) ℝ
  | none, none => Real.pi ^ 2 / 3 - 3
  | none, some i => entropyPowerScoreCovariance (p i)
  | some i, none => entropyPowerScoreCovariance (p i)
  | some i, some j => sphericalPowerMomentCovariance p i j

theorem exponentialScoreCovariance_entropyPower (p : I → ℕ) :
    exponentialScoreCovariance (exponentialEntropyPowerScore p) = sphericalEntropyPowerCovariance p := by
  ext i j
  cases i <;> cases j
  · change (∫ x, exponentialEntropyScore x * exponentialEntropyScore x ∂expMeasure 1) = _
    rw [show (∫ x, exponentialEntropyScore x * exponentialEntropyScore x ∂expMeasure 1) =
        exponentialEntropyScoreVariance by
      unfold exponentialEntropyScoreVariance
      rw [variance_eq_sub memLp_exponentialEntropyScore_two]
      change _ = (∫ x, exponentialEntropyScore x ^ 2 ∂expMeasure 1) -
        (∫ x, exponentialEntropyScore x ∂expMeasure 1) ^ 2
      simp only [integral_exponentialEntropyScore, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, pow_two]]
    exact exponentialEntropyScoreVariance_eq
  · exact integral_exponentialEntropyScore_mul_powerScore _
  · simpa only [exponentialScoreCovariance, exponentialEntropyPowerScore, sphericalEntropyPowerCovariance,
      mul_comm (exponentialPowerScore _ _) (exponentialEntropyScore _)] using
      integral_exponentialEntropyScore_mul_powerScore _
  · exact integral_exponentialPowerScore_mul _ _

variable [Fintype I]

theorem posSemidef_sphericalEntropyPowerCovariance (p : I → ℕ) :
    (sphericalEntropyPowerCovariance p).PosSemidef := by
  rw [← exponentialScoreCovariance_entropyPower]
  exact posSemidef_exponentialScoreCovariance (memLp_exponentialEntropyPowerScore_two p)

def sphericalEntropyPowerGaussianLaw [DecidableEq I] (p : I → ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Option I)) :=
  ⟨multivariateGaussian 0 (sphericalEntropyPowerCovariance p), inferInstance⟩

theorem tendsto_exponentialEntropyPowerLinearFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (exponentialScoreLinearFluctuationLaw (continuous_exponentialEntropyPowerScore p)) atTop
      (𝓝 (sphericalEntropyPowerGaussianLaw p)) := by
  have h := tendsto_exponentialScoreLinearFluctuationLaw (exponentialEntropyPowerScore p)
    (continuous_exponentialEntropyPowerScore p) (memLp_exponentialEntropyPowerScore_two p)
    (integral_exponentialEntropyPowerScore p)
  have hLaw : exponentialScoreGaussianLaw (exponentialEntropyPowerScore p) =
      sphericalEntropyPowerGaussianLaw p := by
    apply ProbabilityMeasure.toMeasure_injective
    change multivariateGaussian 0 (exponentialScoreCovariance (exponentialEntropyPowerScore p)) = _
    rw [exponentialScoreCovariance_entropyPower]
    rfl
  rwa [hLaw] at h

end NHBandPoisson
