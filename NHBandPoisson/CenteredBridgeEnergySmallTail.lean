module

public import NHBandPoisson.CenteredBridgeEnergyLaplace
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail

/-! The lower tail of the centered energy has an exact logarithmic rate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem ae_quadraticRingCenteredBridgeEnergyLaw_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᵐ x ∂(quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂(quadraticRingCenteredBridgeLaw q hq hq' : Measure _).map unitIntervalPathEnergy, 0 ≤ x
  exact (ae_map_iff continuous_unitIntervalPathEnergy.measurable.aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun f ↦ by simp [unitIntervalPathEnergy]; positivity)

theorem realProbabilityLaplace_quadraticRingCenteredBridgeEnergyLaw_eq_sq
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {a : ℝ} (ha : 0 ≤ a) :
    let v := 1 / (2 * (1-q) / 3)
    realProbabilityLaplace (quadraticRingCenteredBridgeEnergyLaw q hq hq') a =
      (realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (a * (v/(4*poissonSwitchVarianceRate))))^2 := by
  intro v
  by_cases h₀ : a = 0
  · simp [h₀,realProbabilityLaplace]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h₀)
  have hv : 0 < v := by dsimp [v]; positivity [sub_pos.mpr hq']
  let b := a * (v/(4*poissonSwitchVarianceRate))
  have hb : 0 < b := by dsimp [b]; positivity [poissonSwitchVarianceRate_pos]
  have he : 2*b*poissonSwitchVarianceRate = a*v/2 := by
    dsimp [b]
    field_simp [poissonSwitchVarianceRate_pos.ne']
    ring
  unfold realProbabilityLaplace
  rw [integral_exp_neg_mul_quadraticRingCenteredBridgeEnergyLaw hq hq' ha',
    integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw hb.le]
  change (let x := Real.sqrt (a*v/2); x / Real.sinh x) = (poissonSwitchBridgeEnergyLaplace b)^2
  rw [poissonSwitchBridgeEnergyLaplace,ite_eq_right hb.ne']
  dsimp only []
  rw [he,Real.sq_sqrt]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.mpr (Real.sqrt_nonneg _))

theorem tendsto_log_quadraticRingCenteredBridgeEnergyLaw_laplace_sq_div_atTop
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let v := 1 / (2 * (1-q) / 3)
    Tendsto (fun s : ℝ ↦ Real.log
      (realProbabilityLaplace (quadraticRingCenteredBridgeEnergyLaw q hq hq') (s^2))/s)
      atTop (𝓝 (-Real.sqrt (v/2))) := by
  intro v
  have hv : 0 < v := by dsimp [v]; positivity [sub_pos.mpr hq']
  let r := Real.sqrt (v/(4*poissonSwitchVarianceRate))
  have hr : 0 < r := by dsimp [r]; positivity [poissonSwitchVarianceRate_pos]
  have hRate : (2:ℝ)*(-(Real.sqrt (2*poissonSwitchVarianceRate)/2)*r) =
      -Real.sqrt (v/2) := by
    rw [show (2:ℝ)*(-(Real.sqrt (2*poissonSwitchVarianceRate)/2)*r) =
      -(Real.sqrt (2*poissonSwitchVarianceRate)*r) by ring]
    dsimp [r]
    rw [← Real.sqrt_mul (by positivity [poissonSwitchVarianceRate_pos])]
    congr 2
    field_simp [poissonSwitchVarianceRate_pos.ne']
    ring
  have h := (tendsto_log_probabilityLaplace_sq_rescaled_div_atTop
    tendsto_log_poissonSwitchBridgeEnergyRawLaw_laplace_sq_div_atTop hr).const_mul (2:ℝ)
  rw [hRate] at h
  refine h.congr fun s ↦ ?_
  rw [realProbabilityLaplace_quadraticRingCenteredBridgeEnergyLaw_eq_sq hq hq' (sq_nonneg s)]
  have he : (r*s)^2 = s^2*(v/(4*poissonSwitchVarianceRate)) := by
    rw [mul_pow,show r^2 = _ from Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])]
    ring
  rw [he,Real.log_pow]
  push_cast
  ring

theorem measureReal_quadraticRingCenteredBridgeEnergyLaw_Iic_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {x : ℝ} (hx : 0 < x) : 0 < (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ).real (Iic x) :=
  measureReal_Iic_pos_of_log_probabilityLaplace_sq_div_atTop
    (ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq')
    (by positivity [sub_pos.mpr hq'])
    (tendsto_log_quadraticRingCenteredBridgeEnergyLaw_laplace_sq_div_atTop hq hq') hx

theorem tendsto_mul_log_measureReal_quadraticRingCenteredBridgeEnergyLaw_Iic
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let v := 1 / (2 * (1-q) / 3)
    Tendsto (fun x : ℝ ↦ x*Real.log ((quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ).real (Iic x)))
      (𝓝[>] 0) (𝓝 (-v/8)) := by
  intro v
  have hv : 0 < v := by dsimp [v]; positivity [sub_pos.mpr hq']
  have h := tendsto_mul_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop
    (ae_quadraticRingCenteredBridgeEnergyLaw_nonneg hq hq')
    (Real.sqrt_pos.mpr (by positivity : 0 < v/2))
    (tendsto_log_quadraticRingCenteredBridgeEnergyLaw_laplace_sq_div_atTop hq hq')
  rw [Real.sq_sqrt (by positivity : 0 ≤ v/2),show -(v/2)/4 = -v/8 by ring] at h
  exact h

theorem tendsto_mul_log_measureReal_quadraticRingCenteredBridgeEnergyLaw_origin_Iic :
    Tendsto (fun x : ℝ ↦ x*Real.log
      ((quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ).real (Iic x)))
      (𝓝[>] 0) (𝓝 (-(3/16:ℝ))) := by
  have h := tendsto_mul_log_measureReal_quadraticRingCenteredBridgeEnergyLaw_Iic le_rfl zero_lt_one
  convert h using 2
  norm_num

end NHBandPoisson
