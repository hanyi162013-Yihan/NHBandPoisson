module

public import NHBandPoisson.PoissonSwitchBridgePeriodicCoordinates
public import NHBandPoisson.UnitIntervalPeriodicParseval
public import NHBandPoisson.GaussianSquareLaplace
public import NHBandPoisson.UnitIntervalHyperbolicProduct
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The two real modes at each positive frequency produce one reciprocal factor
of Euler's hyperbolic sine product. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def centeredBridgeEnergyPartialSum (n : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∑ k ∈ Finset.range n, ((unitIntervalPeriodicCoordinate k false f)^2 +
    (unitIntervalPeriodicCoordinate k true f)^2)

theorem tendsto_centeredBridgeEnergyPartialSum (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ centeredBridgeEnergyPartialSum n f)
      atTop (𝓝 (unitIntervalPathEnergy (unitIntervalCenteredPath f))) :=
  (hasSum_centeredPath_energy_of_periodicCoordinates f).tendsto_sum_nat

private theorem integral_exp_neg_mul_sq_poissonSwitchBridgePeriodicCoordinate
    (i : ℕ × Bool) {a : ℝ} (ha : 0 ≤ a) :
    (∫ f, Real.exp (-a*(unitIntervalPeriodicCoordinate i.1 i.2 f)^2)
      ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      (Real.sqrt (1+2*a*poissonSwitchBridgePeriodicVariance i.1))⁻¹ := by
  let E (x : ℝ) := Real.exp (-a*x^2)
  have hE : Measurable E := (show Continuous E by unfold E; fun_prop).measurable
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let L := unitIntervalPeriodicCoordinate i.1 i.2
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  change (∫ f, E (L f) ∂μ) = _
  rw [← integral_map hL.aemeasurable hE.aestronglyMeasurable]
  change (∫ x, E x ∂μ.map (unitIntervalPeriodicCoordinate i.1 i.2)) = _
  rw [poissonSwitchBrownianBridgePathLaw_map_periodicCoordinate]
  change (∫ x, Real.exp (-a*x^2)
    ∂gaussianReal 0 (poissonSwitchBridgePeriodicVariance i.1).toNNReal) = _
  rw [integral_exp_neg_mul_sq_gaussianReal_zero _ ha,
    Real.coe_toNNReal _ (poissonSwitchBridgePeriodicVariance_pos i.1).le]

set_option maxHeartbeats 9000000 in
theorem integral_exp_neg_mul_centeredBridgeEnergyPartialSum
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ f, Real.exp (-a*centeredBridgeEnergyPartialSum n f)
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      (∏ k ∈ Finset.range n, (1+2*a*poissonSwitchBridgePeriodicVariance k))⁻¹ := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let Z (i : ℕ × Bool) := unitIntervalPeriodicCoordinate i.1 i.2
  let s : Finset (ℕ × Bool) := Finset.range n ×ˢ Finset.univ
  let B (x : ℝ) := Real.exp (-a*x^2)
  have hZ (i : ℕ × Bool) : Measurable (fun f ↦ Z i f) := (Z i).continuous.measurable
  have hB : Measurable B := (show Continuous B by unfold B; fun_prop).measurable
  have hSum (f : C(unitInterval, ℝ)) :
      centeredBridgeEnergyPartialSum n f = ∑ i ∈ s, (Z i f)^2 := by
    rw [show s = Finset.range n ×ˢ Finset.univ from rfl,Finset.sum_product]
    simp only [centeredBridgeEnergyPartialSum,Fintype.sum_bool,Z,add_comm]
  have he (f : C(unitInterval, ℝ)) : Real.exp (-a*centeredBridgeEnergyPartialSum n f) =
      ∏ i ∈ s, B (Z i f) := by
    rw [hSum,Finset.mul_sum,Real.exp_sum]
  have hIndependent := iIndepFun_poissonSwitchBrownianBridge_periodicCoordinates.restrict s
  have h := hIndependent.integral_fun_prod_comp (f := fun _ ↦ B)
    (fun i ↦ (hZ i.val).aemeasurable) (fun _ ↦ hB.aestronglyMeasurable)
  change (∫ f, ∏ i : s, B (Z i.val f) ∂μ) =
      ∏ i : s, ∫ f, B (Z i.val f) ∂μ at h
  have hL (f : C(unitInterval, ℝ)) : (∏ i : s, B (Z i.val f)) = ∏ i ∈ s, B (Z i f) :=
    s.prod_coe_sort (fun i ↦ B (Z i f))
  have hR : (∏ i : s, ∫ f, B (Z i.val f) ∂μ) = ∏ i ∈ s, ∫ f, B (Z i f) ∂μ :=
    s.prod_coe_sort (fun i ↦ ∫ f, B (Z i f) ∂μ)
  simp_rw [hL,hR] at h
  simp_rw [he]
  rw [h]
  have hOne (i : ℕ × Bool) : (∫ f, B (Z i f) ∂μ) =
      (Real.sqrt (1+2*a*poissonSwitchBridgePeriodicVariance i.1))⁻¹ :=
    integral_exp_neg_mul_sq_poissonSwitchBridgePeriodicCoordinate i ha
  simp_rw [hOne]
  rw [show s = Finset.range n ×ˢ Finset.univ from rfl,Finset.prod_product]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [Fintype.prod_bool,← mul_inv,← pow_two,Real.sq_sqrt]
  have hVar := (poissonSwitchBridgePeriodicVariance_pos k).le
  positivity

private theorem tendsto_integral_exp_neg_mul_centeredBridgeEnergyPartialSum
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n ↦ ∫ f, Real.exp (-a*centeredBridgeEnergyPartialSum n f)
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) atTop
      (𝓝 (∫ f, Real.exp (-a*unitIntervalPathEnergy (unitIntervalCenteredPath f))
        ∂(poissonSwitchBrownianBridgePathLaw : Measure _))) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let E (v : ℝ) := Real.exp (-a*v)
  have hE : Continuous E := Real.continuous_exp.comp (continuous_id.const_mul _)
  have hZ (k : ℕ) (b : Bool) : Measurable (fun f ↦ unitIntervalPeriodicCoordinate k b f) :=
    (unitIntervalPeriodicCoordinate k b).continuous.measurable
  have hS (n : ℕ) : Measurable (centeredBridgeEnergyPartialSum n) :=
    Finset.measurable_fun_sum _ fun k _ ↦ ((hZ k false).pow_const 2).add ((hZ k true).pow_const 2)
  change Tendsto (fun n ↦ ∫ f, E (centeredBridgeEnergyPartialSum n f) ∂μ)
    atTop (𝓝 (∫ f, E (unitIntervalPathEnergy (unitIntervalCenteredPath f)) ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ (hE.measurable.comp (hS n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with f
    change ‖Real.exp (-a*centeredBridgeEnergyPartialSum n f)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact ae_of_all _ fun f ↦ (hE.tendsto _).comp (tendsto_centeredBridgeEnergyPartialSum f)

set_option maxHeartbeats 12000000 in
theorem integral_exp_neg_mul_poissonSwitchCenteredBridgeEnergy {a : ℝ} (ha : 0 < a) :
    (∫ f, Real.exp (-a*unitIntervalPathEnergy (unitIntervalCenteredPath f))
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      let x := Real.sqrt (a*poissonSwitchVarianceRate/2)
      x / Real.sinh x := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let x := Real.sqrt (a*poissonSwitchVarianceRate/2)
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos (mul_pos ha poissonSwitchVarianceRate_pos) (by norm_num))
  have hx₂ : x^2 = a*poissonSwitchVarianceRate/2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg ha.le poissonSwitchVarianceRate_pos.le) (by norm_num))
  let C (k : ℕ) := 1+x^2/(unitIntervalSineFrequency k)^2
  have hFactor (n : ℕ) :
      (∫ f, Real.exp (-a*centeredBridgeEnergyPartialSum n f) ∂μ) =
      (∏ k ∈ Finset.range n, C k)⁻¹ := by
    rw [integral_exp_neg_mul_centeredBridgeEnergyPartialSum n ha.le]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    have hF : unitIntervalPeriodicFrequency k = 2*unitIntervalSineFrequency k := by
      unfold unitIntervalPeriodicFrequency unitIntervalSineFrequency
      ring
    unfold C poissonSwitchBridgePeriodicVariance
    rw [hF,hx₂]
    field_simp [(unitIntervalSineFrequency_pos k).ne']
  have hP : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, C k) atTop (𝓝 (Real.sinh x/x)) :=
    tendsto_unitIntervalSineFrequency_product x hx
  have hPos : 0 < Real.sinh x/x := div_pos (Real.sinh_pos_iff.mpr hx) hx
  have hInv := (continuousAt_inv₀ hPos.ne').tendsto.comp hP
  have hQ := hInv.congr fun n ↦ (hFactor n).symm
  have he := tendsto_nhds_unique (tendsto_integral_exp_neg_mul_centeredBridgeEnergyPartialSum ha.le) hQ
  change _ = x/Real.sinh x
  rw [he,inv_div]

end NHBandPoisson.PlanarPoissonSample
