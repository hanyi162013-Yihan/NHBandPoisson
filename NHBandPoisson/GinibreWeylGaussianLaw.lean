module

public import NHBandPoisson.GinibreWeylGaussianIntegral

/-! The normalized eigenvalue law for the Gaussian orbit calculation. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "γ" => (gaussianReal 0 1)
local notation "ω" => Measure.pi (fun _ : F ↦ γ)

def ginibreWeylGaussianDensity (x : F → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ginibreWeylGaussianWeight x/ginibreWeylGaussianMass k)

theorem measurable_ginibreWeylGaussianDensity : Measurable (ginibreWeylGaussianDensity (k:=k)) :=
  ((continuous_ginibreWeylGaussianWeight (k:=k)).div_const _).measurable.ennreal_ofReal

def ginibreWeylGaussianLaw (k : ℕ) : Measure (Fin k → ℝ) :=
  (Measure.pi (fun _ : Fin k ↦ γ)).withDensity ginibreWeylGaussianDensity

instance isProbabilityMeasure_ginibreWeylGaussianLaw (k : ℕ) :
    IsProbabilityMeasure (ginibreWeylGaussianLaw k) := by
  constructor
  rw [ginibreWeylGaussianLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold ginibreWeylGaussianDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ginibreWeylGaussianWeight.div_const _)
    (Eventually.of_forall fun x ↦ div_nonneg (ginibreWeylGaussianWeight_nonneg x)
      (ginibreWeylGaussianMass_pos k).le),integral_div,integral_ginibreWeylGaussianWeight,
    div_self (ginibreWeylGaussianMass_pos k).ne',ENNReal.ofReal_one]

theorem integral_ginibreWeylGaussianLaw_orbital_fourier (a : F → ℝ) :
    (∫ x : F → ℝ,
      ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ))
      ∂ginibreWeylGaussianLaw k) = ∏ i : F, (Real.exp (-(a i)^2/2):ℂ) := by
  rw [ginibreWeylGaussianLaw,integral_withDensity_eq_integral_toReal_smul
    measurable_ginibreWeylGaussianDensity (Eventually.of_forall
      (fun _ ↦ ENNReal.ofReal_lt_top))]
  have h (x : F → ℝ) : (ginibreWeylGaussianDensity x).toReal =
      ginibreWeylGaussianWeight x/ginibreWeylGaussianMass k :=
    ENNReal.toReal_ofReal (div_nonneg (ginibreWeylGaussianWeight_nonneg x)
      (ginibreWeylGaussianMass_pos k).le)
  simp_rw [h,Complex.real_smul,Complex.ofReal_div,div_eq_inv_mul,mul_assoc]
  rw [integral_const_mul,integral_ginibreWeylGaussian_orbital_fourier,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ginibreWeylGaussianMass_pos k).ne'),one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  ring

end NHBandPoisson
