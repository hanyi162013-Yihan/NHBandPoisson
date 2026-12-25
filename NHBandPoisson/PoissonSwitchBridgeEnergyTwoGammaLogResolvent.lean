module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLogResolventIntegral
public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureResolvent
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaLaw

/-! The log-Laplace difference is exactly the integral of the
positive quadrature resolvent error. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace NHBandPoisson.PlanarPoissonSample

local notation "node" => poissonSwitchBridgeEnergyQuadratureNode
local notation "weight" => poissonSwitchBridgeEnergyQuadratureWeight

theorem poissonSwitchBridgeEnergyTwoGammaLaplace_pos {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    0 < poissonSwitchBridgeEnergyTwoGammaLaplace u N :=
  mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu N) (Real.exp_pos _)

private theorem intervalIntegrable_and_integral_twoGamma_log_resolvent
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    let F (t : ℝ) := 2*t*(weight N false/(1+2*t*node N false)+weight N true/(1+2*t*node N true))
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N)-
        Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace u N) := by
  intro F
  let α := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  let δ := poissonSwitchBridgeEnergyTwoGammaShift N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let K (b : Bool) (t : ℝ) := 2*t*weight N b/(1+2*t*node N b)
  have hK (b : Bool) : IntervalIntegrable (K b) volume 0 u ∧
      (∫ t in 0..u, K b t) = α b*(u*θ b-Real.log (1+u*θ b)) := by
    obtain ⟨hI,hE⟩ := intervalIntegrable_and_integral_two_mul_weighted_resolvent
      (w:=weight N b) hu (poissonSwitchBridgeEnergyQuadratureNode_pos N b)
    refine ⟨hI,hE.trans ?_⟩
    have he : u*θ b = 2*u*node N b := by unfold θ poissonSwitchBridgeEnergyTwoGammaScale; ring
    rw [he]
    unfold α poissonSwitchBridgeEnergyTwoGammaShape
    ring
  have he (t : ℝ) : F t = K false t+K true t := by unfold F K; ring
  refine ⟨((hK false).1.add (hK true).1).congr ?_,?_⟩
  · exact fun t _ ↦ (he t).symm
  · simp_rw [he]
    rw [intervalIntegral.integral_add (hK false).1 (hK true).1,(hK false).2,(hK true).2]
    have hp := (poissonSwitchBridgeEnergyPartialLaplace_pos hu N).ne'
    unfold poissonSwitchBridgeEnergyTwoGammaLaplace poissonSwitchBridgeEnergyMeanCorrectedLaplace
    rw [Real.log_mul hp (Real.exp_pos _).ne',Real.log_mul (Real.exp_pos _).ne' hp,
      Real.log_exp,Real.log_exp]
    have hm : δ+α false*θ false+α true*θ true = m := (poissonSwitchBridgeEnergyTwoGamma_parameters N).1
    change α false*(u*θ false-Real.log (1+u*θ false))+α true*(u*θ true-Real.log (1+u*θ true)) =
      (Real.log (poissonSwitchBridgeEnergyPartialLaplace u N)+
        (-u*δ-α false*Real.log (1+u*θ false)-α true*Real.log (1+u*θ true))) -
      (-u*m+Real.log (poissonSwitchBridgeEnergyPartialLaplace u N))
    linear_combination u*hm

theorem intervalIntegrable_and_integral_twoGamma_log_bias
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyQuadratureResolventDefect N (2*t)
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = Real.log (poissonSwitchBridgeEnergyLaplace u)-
        Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N) := by
  intro F
  let X (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let G (t : ℝ) := 2*t*(∑' k : ℕ, (X k)^2/(1+2*t*X k))
  let H (t : ℝ) := 2*t*(weight N false/(1+2*t*node N false)+weight N true/(1+2*t*node N true))
  obtain ⟨hG,hGE⟩ := intervalIntegrable_and_integral_poissonSwitchBridgeEnergy_log_resolvent hu N
  obtain ⟨hH,hHE⟩ := intervalIntegrable_and_integral_twoGamma_log_resolvent hu N
  have he (t : ℝ) : F t = G t-H t := by
    unfold F G H X poissonSwitchBridgeEnergyQuadratureResolventDefect
    ring
  have hGI : IntervalIntegrable G volume 0 u := hG
  have hHI : IntervalIntegrable H volume 0 u := hH
  refine ⟨(hGI.sub hHI).congr (fun t _ ↦ (he t).symm),?_⟩
  simp_rw [he]
  rw [intervalIntegral.integral_sub hGI hHI]
  change (∫ t in 0..u, G t) = _ at hGE
  change (∫ t in 0..u, H t) = _ at hHE
  rw [hGE,hHE]
  ring

end NHBandPoisson.PlanarPoissonSample
