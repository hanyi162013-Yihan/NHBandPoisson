module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTruncation
public import NHBandPoisson.GaussianSquareLaplace
public import NHBandPoisson.UnitIntervalHyperbolicProduct
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Independent sine modes and Euler's product give the exact
Laplace transform of the integrated squared bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyLaplace (a : ℝ) : ℝ :=
  if a = 0 then 1 else
    let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
    Real.sqrt (x/Real.sinh x)

private theorem integral_exp_neg_mul_sq_poissonSwitchBridgeSineCoordinate
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ f, Real.exp (-a*(unitIntervalSineCoordinate n f)^2) ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      (Real.sqrt (1+2*a*poissonSwitchBridgeSineVariance n))⁻¹ := by
  let E (x : ℝ) := Real.exp (-a*x^2)
  have hE : Measurable E := by
    apply Continuous.measurable
    unfold E
    fun_prop
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let L := unitIntervalSineCoordinate n
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  change (∫ f, E (L f) ∂μ) = _
  rw [← integral_map hL.aemeasurable hE.aestronglyMeasurable]
  change (∫ x, E x ∂μ.map (unitIntervalSineCoordinate n)) = _
  rw [poissonSwitchBrownianBridgePathLaw_map_sineCoordinate]
  change (∫ x, Real.exp (-a*x^2) ∂gaussianReal 0 (poissonSwitchBridgeSineVariance n).toNNReal) = _
  rw [integral_exp_neg_mul_sq_gaussianReal_zero _ ha,Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos n).le]

set_option maxHeartbeats 2500000 in
theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ f, Real.exp (-a*poissonSwitchBridgeEnergyPartialSum n f)
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      (Real.sqrt (∏ k ∈ Finset.range n, (1+2*a*poissonSwitchBridgeSineVariance k)))⁻¹ := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let Z (k : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate k f
  let S (n : ℕ) (f : C(unitInterval, ℝ)) := ∑ k ∈ Finset.range n, (Z k f)^2
  let E (v : ℝ) := Real.exp (-a*v)
  have hZ (k : ℕ) : Measurable (Z k) := (unitIntervalSineCoordinate k).continuous.measurable
  change (∫ f, E (S n f) ∂μ) = _
  have he (f : C(unitInterval, ℝ)) :
      E (S n f) = ∏ k ∈ Finset.range n, Real.exp (-a*(Z k f)^2) := by
    unfold E S
    rw [Finset.mul_sum,Real.exp_sum]
  let B (v : ℝ) := Real.exp (-a*v^2)
  have hB : Measurable B := by
    apply Continuous.measurable
    unfold B
    fun_prop
  have hI := iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.restrict (Finset.range n)
  have hEq := hI.integral_fun_prod_comp (f:=fun _ ↦ B)
    (fun k ↦ (hZ k.val).aemeasurable) (fun _ ↦ hB.aestronglyMeasurable)
  simp_rw [he]
  have he' : (∫ f, ∏ k ∈ Finset.range n, Real.exp (-a*(Z k f)^2) ∂μ) =
      ∏ k ∈ Finset.range n, ∫ f, Real.exp (-a*(Z k f)^2) ∂μ := by
    have hh : (∫ f, ∏ k : (Finset.range n : Finset ℕ), B (Z k.val f) ∂μ) =
        ∏ k : (Finset.range n : Finset ℕ), ∫ f, B (Z k.val f) ∂μ := hEq
    have hL (f : C(unitInterval, ℝ)) : (∏ k : (Finset.range n : Finset ℕ), B (Z k.val f)) =
        ∏ k ∈ Finset.range n, B (Z k f) :=
      (Finset.range n).prod_coe_sort (fun k ↦ B (Z k f))
    have hR : (∏ k : (Finset.range n : Finset ℕ), ∫ f, B (Z k.val f) ∂μ) =
        ∏ k ∈ Finset.range n, ∫ f, B (Z k f) ∂μ :=
      (Finset.range n).prod_coe_sort (fun k ↦ ∫ f, B (Z k f) ∂μ)
    simp_rw [hL,hR] at hh
    exact hh
  rw [he']
  have hOne (k : ℕ) : (∫ f, Real.exp (-a*(Z k f)^2) ∂μ) =
      (Real.sqrt (1+2*a*poissonSwitchBridgeSineVariance k))⁻¹ :=
    integral_exp_neg_mul_sq_poissonSwitchBridgeSineCoordinate k ha
  simp_rw [hOne]
  rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun k _ ↦ add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg (by norm_num) ha) (poissonSwitchBridgeSineVariance_pos k).le))]

theorem tendsto_integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n ↦ ∫ f, Real.exp (-a*poissonSwitchBridgeEnergyPartialSum n f)
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) atTop
      (𝓝 (∫ f, Real.exp (-a*unitIntervalPathEnergy f) ∂(poissonSwitchBrownianBridgePathLaw : Measure _))) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let Z (k : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate k f
  let S (n : ℕ) (f : C(unitInterval, ℝ)) := ∑ k ∈ Finset.range n, (Z k f)^2
  let E (v : ℝ) := Real.exp (-a*v)
  have hE : Continuous E := Real.continuous_exp.comp (continuous_id.const_mul _)
  have hZ (k : ℕ) : Measurable (Z k) := (unitIntervalSineCoordinate k).continuous.measurable
  have hS (n : ℕ) : Measurable (S n) := Finset.measurable_fun_sum _ fun k _ ↦ (hZ k).pow_const 2
  change Tendsto (fun n ↦ ∫ f, E (S n f) ∂μ) atTop (𝓝 (∫ f, E (unitIntervalPathEnergy f) ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ (hE.measurable.comp (hS n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with f
    change ‖Real.exp (-a*S n f)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact ae_of_all _ fun f ↦ (hE.tendsto _).comp (hasSum_unitIntervalSineCoordinate_sq f).tendsto_sum_nat

set_option maxHeartbeats 17000000 in
theorem integral_exp_neg_mul_poissonSwitchBrownianBridgeEnergy {a : ℝ} (ha : 0 ≤ a) :
    (∫ f, Real.exp (-a*unitIntervalPathEnergy f) ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      poissonSwitchBridgeEnergyLaplace a := by
  by_cases h₀ : a = 0
  · simp [h₀,poissonSwitchBridgeEnergyLaplace]
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let Z (k : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate k f
  let S (n : ℕ) (f : C(unitInterval, ℝ)) := ∑ k ∈ Finset.range n, (Z k f)^2
  let E (v : ℝ) := Real.exp (-a*v)
  have hA : Tendsto (fun n ↦ ∫ f, E (S n f) ∂μ) atTop
      (𝓝 (∫ f, E (unitIntervalPathEnergy f) ∂μ)) :=
    tendsto_integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum ha
  let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne ha (Ne.symm h₀)))
    poissonSwitchVarianceRate_pos)
  have hx₂ : x^2 = 2*a*poissonSwitchVarianceRate := Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])
  let C (k : ℕ) := 1+x^2/(unitIntervalSineFrequency k)^2
  have hFactor (n : ℕ) : (∫ f, E (S n f) ∂μ) = (Real.sqrt (∏ k ∈ Finset.range n, C k))⁻¹ := by
    change (∫ f, Real.exp (-a*poissonSwitchBridgeEnergyPartialSum n f) ∂μ) = _
    rw [integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialSum n ha]
    congr 2
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    unfold C poissonSwitchBridgeSineVariance
    rw [hx₂]
    ring
  have hP : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, C k) atTop (𝓝 (Real.sinh x/x)) :=
    tendsto_unitIntervalSineFrequency_product x hx
  have hPos : 0 < Real.sinh x/x := div_pos (Real.sinh_pos_iff.mpr hx) hx
  have hInv : ContinuousAt (fun w : ℝ ↦ (Real.sqrt w)⁻¹) (Real.sinh x/x) :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hPos).ne'
  have hQ : Tendsto (fun n ↦ ∫ f, E (S n f) ∂μ) atTop (𝓝 ((Real.sqrt (Real.sinh x/x))⁻¹)) :=
    (hInv.tendsto.comp hP).congr fun n ↦ (hFactor n).symm
  have hEq := tendsto_nhds_unique hA hQ
  change (∫ f, E (unitIntervalPathEnergy f) ∂μ) = _
  rw [hEq,← Real.sqrt_inv,inv_div,poissonSwitchBridgeEnergyLaplace,ite_eq_right h₀]

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, Real.exp (-a*x) ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)) =
      poissonSwitchBridgeEnergyLaplace (a/(4/Real.pi)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  let E (x : ℝ) := Real.exp (-a*x)
  have hS : Measurable S := (show Continuous S from continuous_id.const_smul c).measurable
  have hG := continuous_unitIntervalPathEnergy.measurable
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hc : c^2 = (4/Real.pi)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]
  change (∫ x, E x ∂(μ.map S).map unitIntervalPathEnergy) = _
  rw [Measure.map_map hG hS,integral_map (hG.comp hS).aemeasurable hE.aestronglyMeasurable]
  have he (f : C(unitInterval, ℝ)) : E ((unitIntervalPathEnergy ∘ S) f) =
      Real.exp (-(a/(4/Real.pi))*unitIntervalPathEnergy f) := by
    change Real.exp (-a*unitIntervalPathEnergy (c • f)) = _
    rw [unitIntervalPathEnergy_smul,hc,div_eq_mul_inv]
    congr 1
    ring
  simp_rw [he]
  exact integral_exp_neg_mul_poissonSwitchBrownianBridgeEnergy (div_nonneg ha (by positivity))

end NHBandPoisson.PlanarPoissonSample
