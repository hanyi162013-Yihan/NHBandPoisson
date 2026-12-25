module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoGammaLogResolvent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The resolvent bounds sandwich the log-Laplace bias between
the leading sixth-power defect and a vanishing relative correction. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3000000 in
theorem poissonSwitchBridgeEnergyTwoGammaLogBias_bounds
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    let E := poissonSwitchBridgeEnergyQuadratureSixthDefect N
    let d := poissonSwitchBridgeEnergyQuadratureResolventDenominator N (2*u)
    let M := d^2*(1+2*u*poissonSwitchBridgeSineVariance N)
    let C := (32*u^6/6)*E
    C/M ≤ Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N) ∧
    Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N) ≤ C := by
  intro E d M C
  let x := poissonSwitchBridgeSineVariance N
  let D (t : ℝ) := poissonSwitchBridgeEnergyQuadratureResolventDenominator N (2*t)
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyQuadratureResolventDefect N (2*t)
  let L (t : ℝ) := (32*E/M)*t^5
  let U (t : ℝ) := (32*E)*t^5
  have hx : 0 < x := poissonSwitchBridgeSineVariance_pos N
  have hE : 0 ≤ E := (poissonSwitchBridgeEnergyQuadratureSixthDefect_pos N).le
  have hd : 0 < d := poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos N (by positivity)
  have hM : 0 < M := by unfold M; positivity
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 u) : L t ≤ F t ∧ F t ≤ U t := by
    have ht₀ := ht.1
    have h₀ : 0 ≤ 2*t := by positivity
    have hBt := poissonSwitchBridgeEnergyQuadratureResolventDefect_bounds N h₀
    have hD : 0 < D t := poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos N h₀
    have hDle : D t ≤ d := poissonSwitchBridgeEnergyQuadratureResolventDenominator_mono N h₀
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
    have hD₁ : 1 ≤ D t := by
      change 1 ≤ 1+(2*t)*poissonSwitchBridgeEnergyQuadratureSlope N+
        (2*t)^2*poissonSwitchBridgeEnergyQuadratureConstant N
      have hA := (poissonSwitchBridgeEnergyQuadratureSlope_pos N).le
      have hB := (poissonSwitchBridgeEnergyQuadratureConstant_pos N).le
      have h₁ : 0 ≤ 2*t*poissonSwitchBridgeEnergyQuadratureSlope N := by positivity
      have h₂ : 0 ≤ (2*t)^2*poissonSwitchBridgeEnergyQuadratureConstant N := by positivity
      linarith
    have hh : 0 < 1+2*t*x := by positivity
    have hDen : (D t)^2*(1+2*t*x) ≤ M := by
      change (D t)^2*(1+2*t*x) ≤ d^2*(1+2*u*x)
      exact mul_le_mul (pow_le_pow_left₀ hD.le hDle 2)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) hx.le)) hh.le (sq_nonneg _)
    have hLow : ((2*t)^4*E)/M ≤ (2*t)^4/(D t)^2*(E/(1+2*t*x)) := by
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    have hUp : (2*t)^4/(D t)^2*E ≤ (2*t)^4*E := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact div_le_self (by positivity) (one_le_pow₀ hD₁)
    have h₁ := mul_le_mul_of_nonneg_left (hLow.trans hBt.1) h₀
    have h₂ := mul_le_mul_of_nonneg_left (hBt.2.trans hUp) h₀
    constructor
    · convert h₁ using 1
      unfold L
      ring
    · convert h₂ using 1
      unfold U
      ring
  obtain ⟨hFI,hFE⟩ := intervalIntegrable_and_integral_twoGamma_log_bias hu N
  change (∫ t in 0..u, F t) = _ at hFE
  have hLI : IntervalIntegrable L volume 0 u := (show Continuous L by unfold L; fun_prop).intervalIntegrable _ _
  have hUI : IntervalIntegrable U volume 0 u := (show Continuous U by unfold U; fun_prop).intervalIntegrable _ _
  have hLE : (∫ t in 0..u, L t) = C/M := by
    unfold L C
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have hUE : (∫ t in 0..u, U t) = C := by
    unfold U C
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  rw [← hFE,← hLE,← hUE]
  exact ⟨intervalIntegral.integral_mono_on hu hLI hFI fun t ht ↦ (hPoint t ht).1,
    intervalIntegral.integral_mono_on hu hFI hUI fun t ht ↦ (hPoint t ht).2⟩

theorem poissonSwitchBridgeEnergyTwoGammaLaplace_lt {u : ℝ} (hu : 0 < u) (N : ℕ) :
    poissonSwitchBridgeEnergyTwoGammaLaplace u N < poissonSwitchBridgeEnergyLaplace u := by
  have h := (poissonSwitchBridgeEnergyTwoGammaLogBias_bounds hu.le N).1
  have hE := poissonSwitchBridgeEnergyQuadratureSixthDefect_pos N
  have hd := poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos N (b:=2*u) (by positivity)
  have hx := poissonSwitchBridgeSineVariance_pos N
  have hL : 0 < ((32*u^6/6)*poissonSwitchBridgeEnergyQuadratureSixthDefect N)/
      ((poissonSwitchBridgeEnergyQuadratureResolventDenominator N (2*u))^2*
        (1+2*u*poissonSwitchBridgeSineVariance N)) := by positivity
  have hLt := sub_pos.mp (hL.trans_le h)
  exact (Real.log_lt_log_iff (poissonSwitchBridgeEnergyTwoGammaLaplace_pos hu.le N)
    (poissonSwitchBridgeEnergyLaplace_pos hu.le)).mp hLt

end NHBandPoisson.PlanarPoissonSample
