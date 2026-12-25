module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplaceAtInfinity
public import NHBandPoisson.PositiveHalfBinomialSeries

/-! The hyperbolic Laplace transform divided by its argument is the
sum of positive square-root exponentials times a gamma power. -/

@[expose] public noncomputable section

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyLaplaceRootScale : ℝ :=
  Real.sqrt (2*poissonSwitchVarianceRate)

theorem poissonSwitchBridgeEnergyLaplaceRootScale_pos : 0 < poissonSwitchBridgeEnergyLaplaceRootScale := by
  unfold poissonSwitchBridgeEnergyLaplaceRootScale
  positivity [poissonSwitchVarianceRate_pos]

def poissonSwitchBridgeEnergySmallTailSeriesParameter (n : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyLaplaceRootScale*((n:ℝ)+1/4)

theorem poissonSwitchBridgeEnergySmallTailSeriesParameter_pos (n : ℕ) :
    0 < poissonSwitchBridgeEnergySmallTailSeriesParameter n := by
  unfold poissonSwitchBridgeEnergySmallTailSeriesParameter
  positivity [poissonSwitchBridgeEnergyLaplaceRootScale_pos]

private theorem poissonSwitchBridgeEnergyLaplace_div_eq_reciprocalSqrt {u : ℝ} (hu : 0 < u) :
    let k := poissonSwitchBridgeEnergyLaplaceRootScale
    let r := k*Real.sqrt u
    poissonSwitchBridgeEnergyLaplace u/u =
      Real.sqrt (2*k)*(1/u)^(3/4:ℝ)*Real.exp (-r/2)*(1/Real.sqrt (1-Real.exp (-2*r))) := by
  intro k r
  have hk : 0 < k := poissonSwitchBridgeEnergyLaplaceRootScale_pos
  have hR : 0 < r := mul_pos hk (Real.sqrt_pos.mpr hu)
  have hs : Real.sqrt (2*u*poissonSwitchVarianceRate) = r := by
    rw [show 2*u*poissonSwitchVarianceRate = (2*poissonSwitchVarianceRate)*u by ring,
      Real.sqrt_mul (by positivity [poissonSwitchVarianceRate_pos])]
    rfl
  have hB : 0 < 1-Real.exp (-2*r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hE : Real.exp r*Real.exp (-2*r) = Real.exp (-r) := by rw [← Real.exp_add]; congr 1; ring
  have hSin : Real.sinh r = Real.exp r*(1-Real.exp (-2*r))/2 := by rw [Real.sinh_eq,mul_sub,mul_one,hE]
  rw [poissonSwitchBridgeEnergyLaplace,ite_eq_right hu.ne',hs]
  change Real.sqrt (r/Real.sinh r)/u = _
  rw [hSin]
  have h₁ : 0 < Real.sqrt (r/(Real.exp r*(1-Real.exp (-2*r))/2))/u := by positivity
  have h₂ : 0 < Real.sqrt (2*k)*(1/u)^(3/4:ℝ)*Real.exp (-r/2)*(1/Real.sqrt (1-Real.exp (-2*r))) := by positivity
  apply Real.log_injOn_pos h₁ h₂
  have hLog : Real.log r = Real.log k+Real.log u/2 := by
    unfold r
    rw [Real.log_mul hk.ne' (Real.sqrt_pos.mpr hu).ne',Real.log_sqrt hu.le]
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_exp,Real.log_sqrt,Real.log_rpow,
    Real.log_one,hLog]
  ring

theorem hasSum_poissonSwitchBridgeEnergyLaplaceSmallTailSeries {u : ℝ} (hu : 0 < u) :
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    HasSum (fun n : ℕ ↦ K*reciprocalSqrtSeriesCoefficient n*
      (Real.exp (-2*poissonSwitchBridgeEnergySmallTailSeriesParameter n*Real.sqrt u)*(1/u)^(3/4:ℝ)))
      (poissonSwitchBridgeEnergyLaplace u/u) := by
  intro K
  let k := poissonSwitchBridgeEnergyLaplaceRootScale
  let r := k*Real.sqrt u
  have hr : 0 < r := mul_pos poissonSwitchBridgeEnergyLaplaceRootScale_pos (Real.sqrt_pos.mpr hu)
  have hz₀ : 0 ≤ Real.exp (-2*r) := (Real.exp_pos _).le
  have hz₁ : Real.exp (-2*r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_reciprocalSqrtSeries hz₀ hz₁).mul_left (K*(1/u)^(3/4:ℝ)*Real.exp (-r/2))
  have he : poissonSwitchBridgeEnergyLaplace u/u =
      K*(1/u)^(3/4:ℝ)*Real.exp (-r/2)*(1/Real.sqrt (1-Real.exp (-2*r))) :=
    poissonSwitchBridgeEnergyLaplace_div_eq_reciprocalSqrt hu
  rw [← he] at h
  refine h.congr_fun fun n ↦ ?_
  have hh : Real.exp (-r/2)*(Real.exp (-2*r))^n =
      Real.exp (-2*poissonSwitchBridgeEnergySmallTailSeriesParameter n*Real.sqrt u) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold r k poissonSwitchBridgeEnergySmallTailSeriesParameter
    ring
  rw [← hh]
  ring

end NHBandPoisson.PlanarPoissonSample
