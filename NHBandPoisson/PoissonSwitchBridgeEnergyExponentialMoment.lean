module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTruncation
public import NHBandPoisson.GaussianSquareLaplace
public import NHBandPoisson.UnitIntervalSineProduct
public import Mathlib.Probability.Independence.Integration

/-! Positive exponential moments of the bridge energy are finite
below the critical inverse of twice the largest sine variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyCriticalExponent : ℝ :=
  Real.pi^2/(2*poissonSwitchVarianceRate)

theorem poissonSwitchBridgeEnergyCriticalExponent_pos : 0 < poissonSwitchBridgeEnergyCriticalExponent :=
  div_pos (pow_pos Real.pi_pos 2) (mul_pos (by norm_num) poissonSwitchVarianceRate_pos)

private theorem lintegral_exp_mul_sq_poissonSwitchBridgeSineCoordinate
    (k : ℕ) {a : ℝ} (ha : 0 < 1-2*a*poissonSwitchBridgeSineVariance k) :
    (∫⁻ f, ENNReal.ofReal (Real.exp (a*(unitIntervalSineCoordinate k f)^2))
      ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
        ENNReal.ofReal ((Real.sqrt (1-2*a*poissonSwitchBridgeSineVariance k))⁻¹) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let L := unitIntervalSineCoordinate k
  let v := (poissonSwitchBridgeSineVariance k).toNNReal
  let E (x : ℝ) := Real.exp (-(-a)*x^2)
  have hE : Measurable E := by fun_prop
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  have hv : (v:ℝ) = poissonSwitchBridgeSineVariance k :=
    Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos k).le
  have hp : 0 < 1+2*(-a)*(v:ℝ) := by
    rw [hv]
    linarith
  have hI := (integrable_exp_neg_mul_sq_gaussianReal_zero_iff v (-a)).mpr hp
  have hE' (x : ℝ) : Real.exp (a*x^2) = E x := by simp [E]
  simp_rw [hE']
  change (∫⁻ f, ENNReal.ofReal (E (L f)) ∂μ) = _
  rw [← lintegral_map hE.ennreal_ofReal hL]
  change (∫⁻ x, ENNReal.ofReal (E x) ∂μ.map L) = _
  rw [poissonSwitchBrownianBridgePathLaw_map_sineCoordinate]
  change (∫⁻ x, ENNReal.ofReal (E x) ∂gaussianReal 0 v) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_mul_sq_gaussianReal_zero_of_pos v hp,hv]
  congr 2
  ring

theorem lintegral_exp_mul_poissonSwitchBridgeSineBlock (m n : ℕ) {a : ℝ}
    (hPrec : ∀ k : ℕ, 0 < 1-2*a*poissonSwitchBridgeSineVariance (k+m)) :
    (∫⁻ f, ENNReal.ofReal (Real.exp (a*(∑ k ∈ Finset.range n, (unitIntervalSineCoordinate (k+m) f)^2)))
        ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      ENNReal.ofReal ((Real.sqrt (∏ k ∈ Finset.range n, (1-2*a*poissonSwitchBridgeSineVariance (k+m))))⁻¹) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let Z (k : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate (k+m) f
  let B (v : ℝ) := ENNReal.ofReal (Real.exp (a*v^2))
  have hB : Measurable B := by fun_prop
  have hZ (k : ℕ) : Measurable (Z k) := (unitIntervalSineCoordinate (k+m)).continuous.measurable
  have hIndZ : iIndepFun Z μ :=
    iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.precomp
      (show Function.Injective (fun k : ℕ ↦ k+m) from fun _ _ h ↦ Nat.add_right_cancel h)
  have hInd : iIndepFun (fun k f ↦ B (Z k f)) μ := hIndZ.comp (fun _ ↦ B) (fun _ ↦ hB)
  have he (f : C(unitInterval, ℝ)) :
      ENNReal.ofReal (Real.exp (a*(∑ k ∈ Finset.range n, (Z k f)^2))) =
        ∏ k ∈ Finset.range n, B (Z k f) := by
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  change (∫⁻ f, ENNReal.ofReal (Real.exp (a*(∑ k ∈ Finset.range n, (Z k f)^2))) ∂μ) = _
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd (fun k ↦ hB.comp (hZ k))]
  have hOne (k : ℕ) : (∫⁻ f, B (Z k f) ∂μ) =
      ENNReal.ofReal ((Real.sqrt (1-2*a*poissonSwitchBridgeSineVariance (k+m)))⁻¹) :=
    lintegral_exp_mul_sq_poissonSwitchBridgeSineCoordinate (k+m) (hPrec k)
  simp_rw [hOne]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Finset.prod_inv_distrib,← Real.sqrt_prod _ (fun k _ ↦ (hPrec k).le)]

set_option maxHeartbeats 2000000 in
theorem lintegral_exp_mul_poissonSwitchBridgeEnergyRemainder_of_product
    (m : ℕ) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    (hPrec : ∀ k : ℕ, 0 < 1-2*a*poissonSwitchBridgeSineVariance (k+m))
    (hProd : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-2*a*poissonSwitchBridgeSineVariance (k+m)))
      atTop (𝓝 C)) :
    (∫⁻ f, ENNReal.ofReal (Real.exp (a*(unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum m f)))
        ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      ENNReal.ofReal ((Real.sqrt C)⁻¹) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let S := poissonSwitchBridgeEnergyPartialSum
  let R (n : ℕ) (f : C(unitInterval, ℝ)) := S (m+n) f-S m f
  let T (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-S m f
  let E (v : ℝ) := ENNReal.ofReal (Real.exp (a*v))
  have hE : Continuous E := ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_id.const_mul a))
  have hR (n : ℕ) : Measurable (R n) :=
    (continuous_poissonSwitchBridgeEnergyPartialSum (m+n)).measurable.sub
      (continuous_poissonSwitchBridgeEnergyPartialSum m).measurable
  have hSum (n : ℕ) (f : C(unitInterval, ℝ)) :
      R n f = ∑ k ∈ Finset.range n, (unitIntervalSineCoordinate (k+m) f)^2 := by
    change S (m+n) f-S m f = _
    unfold S poissonSwitchBridgeEnergyPartialSum
    rw [Finset.sum_range_add,add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
  have hLim : Tendsto (fun n ↦ ∫⁻ f, E (R n f) ∂μ) atTop (𝓝 (∫⁻ f, E (T f) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n ↦ (hE.measurable.comp (hR n)).aemeasurable
    · apply ae_of_all
      intro f n l hnl
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha
      rw [hSum,hSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnl) fun _ _ _ ↦ sq_nonneg _
    · apply ae_of_all
      intro f
      have h := (hasSum_unitIntervalSineCoordinate_sq f).tendsto_sum_nat.comp (tendsto_add_atTop_nat m)
      apply (hE.tendsto _).comp
      refine (h.sub_const (S m f)).congr fun n ↦ ?_
      change S (n+m) f-S m f = S (m+n) f-S m f
      rw [Nat.add_comm n m]
  have hInv : ContinuousAt (fun w : ℝ ↦ (Real.sqrt w)⁻¹) C :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hC).ne'
  have hQ : Tendsto (fun n ↦ ∫⁻ f, E (R n f) ∂μ) atTop
      (𝓝 (ENNReal.ofReal ((Real.sqrt C)⁻¹))) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp (hInv.tendsto.comp hProd)).congr
    intro n
    simp_rw [hSum]
    exact (lintegral_exp_mul_poissonSwitchBridgeSineBlock m n hPrec).symm
  exact tendsto_nhds_unique hLim hQ

set_option maxHeartbeats 2000000 in
theorem lintegral_exp_mul_poissonSwitchBrownianBridgeEnergy {a : ℝ}
    (ha : 0 < a) (hcrit : a < poissonSwitchBridgeEnergyCriticalExponent) :
    (∫⁻ f, ENNReal.ofReal (Real.exp (a*unitIntervalPathEnergy f))
      ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      ENNReal.ofReal (let x := Real.sqrt (2*a*poissonSwitchVarianceRate); Real.sqrt (x/Real.sin x)) := by
  let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
  have hx : 0 < x := Real.sqrt_pos_of_pos (by positivity [poissonSwitchVarianceRate_pos])
  have hx₂ : x^2 = 2*a*poissonSwitchVarianceRate := Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])
  have hσ : 0 < 2*poissonSwitchVarianceRate := by positivity [poissonSwitchVarianceRate_pos]
  have hπ : x < Real.pi := by
    apply (sq_lt_sq₀ hx.le Real.pi_pos.le).mp
    rw [hx₂]
    have h := (lt_div_iff₀ hσ).mp hcrit
    linarith
  let C (k : ℕ) := 1-x^2/(unitIntervalSineFrequency k)^2
  have hC (k : ℕ) : 0 < C k := by
    have hFreq : Real.pi ≤ unitIntervalSineFrequency k := by
      unfold unitIntervalSineFrequency
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) Real.pi_pos.le]
    exact sub_pos.mpr ((div_lt_one (pow_pos (unitIntervalSineFrequency_pos k) 2)).mpr
      ((sq_lt_sq₀ hx.le (unitIntervalSineFrequency_pos k).le).mpr (hπ.trans_le hFreq)))
  have hTerm (k : ℕ) : 1-2*a*poissonSwitchBridgeSineVariance k = C k := by
    unfold C poissonSwitchBridgeSineVariance
    rw [hx₂]
    ring
  have hP : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-2*a*poissonSwitchBridgeSineVariance (k+0)))
      atTop (𝓝 (Real.sin x/x)) := by
    simp_rw [Nat.add_zero,hTerm]
    exact tendsto_unitIntervalSineFrequency_real_product x hx
  have hPos : 0 < Real.sin x/x := div_pos (Real.sin_pos_of_pos_of_lt_pi hx hπ) hx
  have hPrec (k : ℕ) : 0 < 1-2*a*poissonSwitchBridgeSineVariance (k+0) := by
    rw [Nat.add_zero,hTerm]
    exact hC k
  have hEq := lintegral_exp_mul_poissonSwitchBridgeEnergyRemainder_of_product 0 ha.le hPos hPrec hP
  simpa only [poissonSwitchBridgeEnergyPartialSum,Finset.range_zero,Finset.sum_empty,sub_zero,
    ← Real.sqrt_inv,inv_div] using hEq

theorem integrable_exp_mul_poissonSwitchBrownianBridgeEnergy_iff (a : ℝ) :
    Integrable (fun f ↦ Real.exp (a*unitIntervalPathEnergy f))
      (poissonSwitchBrownianBridgePathLaw:Measure _) ↔ a < poissonSwitchBridgeEnergyCriticalExponent := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let E := unitIntervalPathEnergy
  let G (f : C(unitInterval, ℝ)) := Real.exp (a*E f)
  have hG : Measurable G := Real.continuous_exp.measurable.comp (continuous_unitIntervalPathEnergy.measurable.const_mul a)
  have hG₀ (f : C(unitInterval, ℝ)) : 0 ≤ G f := (Real.exp_pos _).le
  by_cases ha : 0 < a
  · constructor
    · intro hI
      let L := unitIntervalSineCoordinate 0
      let v := (poissonSwitchBridgeSineVariance 0).toNNReal
      let F (x : ℝ) := Real.exp (-(-a)*x^2)
      have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
      have hF : Measurable F := by fun_prop
      have hS (f : C(unitInterval, ℝ)) : (L f)^2 ≤ E f := by
        simpa [poissonSwitchBridgeEnergyPartialSum,L,E] using poissonSwitchBridgeEnergyPartialSum_le 1 f
      have hI' : Integrable (F ∘ L) μ := by
        apply hI.mono' (hF.comp hL).aestronglyMeasurable
        apply ae_of_all
        intro f
        rw [Function.comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le]
        change Real.exp (-(-a)*(L f)^2) ≤ Real.exp (a*E f)
        rw [neg_neg]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS f) ha.le)
      have hMap : μ.map (fun f ↦ L f) = gaussianReal 0 v :=
        poissonSwitchBrownianBridgePathLaw_map_sineCoordinate 0
      have hF' := (integrable_map_measure
        (μ:=μ) (f:=fun f ↦ L f) (g:=F) hF.aestronglyMeasurable hL.aemeasurable).mpr hI'
      rw [hMap] at hF'
      have hp := (integrable_exp_neg_mul_sq_gaussianReal_zero_iff v (-a)).mp hF'
      have hv : (v:ℝ) = poissonSwitchVarianceRate/Real.pi^2 := by
        rw [Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos 0).le]
        simp [poissonSwitchBridgeSineVariance,unitIntervalSineFrequency]
      rw [hv] at hp
      unfold poissonSwitchBridgeEnergyCriticalExponent
      apply (lt_div_iff₀ (mul_pos (by norm_num) poissonSwitchVarianceRate_pos)).mpr
      have he : (2*a*poissonSwitchVarianceRate)/Real.pi^2 =
          -(2*(-a)*(poissonSwitchVarianceRate/Real.pi^2)) := by ring
      have h := (div_lt_one (pow_pos Real.pi_pos 2)).mp (show (2*a*poissonSwitchVarianceRate)/Real.pi^2 < 1 by
        rw [he]
        linarith)
      linarith
    · intro hcrit
      rw [← lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable (ae_of_all _ hG₀)]
      exact (lintegral_exp_mul_poissonSwitchBrownianBridgeEnergy ha hcrit).trans_ne ENNReal.ofReal_ne_top
  · refine ⟨fun _ ↦ (le_of_not_gt ha).trans_lt poissonSwitchBridgeEnergyCriticalExponent_pos,fun _ ↦ ?_⟩
    apply (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
    apply ae_of_all
    intro f
    rw [Real.norm_of_nonneg (hG₀ f)]
    apply Real.exp_le_one_iff.mpr
    have hE₀ : 0 ≤ E f := by
      simpa [E,poissonSwitchBridgeEnergyPartialSum] using poissonSwitchBridgeEnergyPartialSum_le 0 f
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hE₀

theorem integral_exp_mul_poissonSwitchBrownianBridgeEnergy {a : ℝ}
    (ha : 0 < a) (hcrit : a < poissonSwitchBridgeEnergyCriticalExponent) :
    (∫ f, Real.exp (a*unitIntervalPathEnergy f) ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      let x := Real.sqrt (2*a*poissonSwitchVarianceRate)
      Real.sqrt (x/Real.sin x) := by
  have hI := (integrable_exp_mul_poissonSwitchBrownianBridgeEnergy_iff a).mpr hcrit
  have h₀ : ∀ f : C(unitInterval, ℝ), 0 ≤ Real.exp (a*unitIntervalPathEnergy f) := fun _ ↦ (Real.exp_pos _).le
  have h := lintegral_exp_mul_poissonSwitchBrownianBridgeEnergy ha hcrit
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h₀)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h₀) (Real.sqrt_nonneg _)).mp h

end NHBandPoisson.PlanarPoissonSample
