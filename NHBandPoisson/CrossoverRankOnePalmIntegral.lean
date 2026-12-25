module

public import NHBandPoisson.CrossoverPalmGaussianCancellation
public import Mathlib.MeasureTheory.Integral.Prod

/-! Combining the angular Gaussian expectation with the winding
sum gives the two-mark density multiplying the shifted real bridge. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)
local notation "A" => AddCircle (1:ℝ)

theorem crossoverRankOnePalm_twoTime_integrand (T : ℝ≥0) (hT : 0<T) (s t : unitInterval)
    (g : P → ℂ) (hg : Measurable g) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let H := ((crossoverRankOneMarkDensity T ((s:ℝ):A) ((t:ℝ):A)).toReal:ℂ)
    (∑' m : ℤ, (-1:ℂ)^m*Complex.exp
      (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(((t:ℝ)-(s:ℝ):ℝ):ℂ))*
      (∫ p : P×P, ((Real.exp (p.1 s-p.1 t):ℂ)*g p.1)*
        Complex.exp (-((p.2 s-p.2 t:ℝ):ℂ)*Complex.I) ∂μ.prod μ)) =
      H*(∫ y, g (y+crossoverBridgeDrift T s t) ∂μ) := by
  intro μ H
  rw [tsum_mul_right,crossoverRankOne_signedWindingSeries_eq_markDensity T hT s t,
    integral_prod_mul (μ:=μ) (ν:=μ) (fun x : P ↦ (Real.exp (x s-x t):ℂ)*g x)
      (fun y : P ↦ Complex.exp (-((y s-y t:ℝ):ℂ)*Complex.I))]
  have h := crossoverBrownianBridge_increment_phase_cancellation (T:ℝ) (by positivity) s t g hg
  rw [mul_comm (∫ x : P, (Real.exp (x s-x t):ℂ)*g x ∂μ),h]

theorem crossoverRankOnePalm_twoTime_unit_integrand (T : ℝ≥0) (hT : 0<T) (s t : unitInterval) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    (∑' m : ℤ, (-1:ℂ)^m*Complex.exp
      (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(((t:ℝ)-(s:ℝ):ℝ):ℂ))*
      (∫ p : P×P, (Real.exp (p.1 s-p.1 t):ℂ)*
        Complex.exp (-((p.2 s-p.2 t:ℝ):ℂ)*Complex.I) ∂μ.prod μ)) =
      ((crossoverRankOneMarkDensity T ((s:ℝ):A) ((t:ℝ):A)).toReal:ℂ) := by
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    crossoverRankOnePalm_twoTime_integrand T hT s t (fun _ ↦ 1) measurable_const

end NHBandPoisson
