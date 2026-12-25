module

public import NHBandPoisson.PoissonSwitchBridgeMixedMoment
public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral
public import NHBandPoisson.PoissonSwitchBridgeEnergyAtomless

/-! Integrating the Gaussian mixed fourth moment gives the exact
second moment and variance of the bridge energy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 14000000 in
theorem integrable_energy_sq_and_integral_poissonSwitchBrownianBridgePathLaw :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ (unitIntervalPathEnergy f)^2) μ ∧
      (∫ f, (unitIntervalPathEnergy f)^2 ∂μ) = poissonSwitchVarianceRate^2/20 := by
  intro μ
  let ν := unitIntervalUniformReal
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let p (t : ℝ) := (P t:ℝ)
  let V (t : ℝ) := t-t^2
  let K := unitIntervalBridgeCovarianceKernel
  let H (x : ℝ × ℝ) := K (p x.1) (p x.2)^2
  let J (x : ℝ × ℝ) := V (p x.1)*V (p x.2)
  let S (x : C(unitInterval, ℝ) × (ℝ × ℝ)) := (x.1 (P x.2.1))^2*(x.1 (P x.2.2))^2
  let σ := poissonSwitchVarianceRate
  have hP : Continuous P := continuous_projIcc
  have hp : Continuous p := continuous_subtype_val.comp hP
  have hV : Continuous V := continuous_id.sub (continuous_id.pow 2)
  have hH : Continuous H := (continuous_unitIntervalBridgeCovarianceKernel.comp
    ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))).pow 2
  have hJ : Continuous J :=
    ((hV.comp hp).comp continuous_fst).mul ((hV.comp hp).comp continuous_snd)
  have hS : Continuous S :=
    ((continuous_fst.eval (hP.comp (continuous_fst.comp continuous_snd))).pow 2).mul
      ((continuous_fst.eval (hP.comp (continuous_snd.comp continuous_snd))).pow 2)
  have hP0 (t : ℝ) : 0 ≤ p t := (P t).2.1
  have hP1 (t : ℝ) : p t ≤ 1 := (P t).2.2
  have hVb (t : ℝ) : 0 ≤ V (p t) ∧ V (p t) ≤ 1 := by
    have h : 0 ≤ p t*(1-p t) := mul_nonneg (hP0 t) (sub_nonneg.mpr (hP1 t))
    have h' : p t*(1-p t) ≤ p t :=
      mul_le_of_le_one_right (hP0 t) (by linarith [hP0 t])
    dsimp [V]
    exact ⟨by linarith,by linarith [hP1 t]⟩
  have hHb (x : ℝ × ℝ) : H x ≤ 4 := by
    have hMin : |min (p x.1) (p x.2)| ≤ 1 := by
      rw [abs_of_nonneg (le_min (hP0 x.1) (hP0 x.2))]
      exact (min_le_left _ _).trans (hP1 x.1)
    have hMul : |p x.1*p x.2| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hP0 x.1) (hP0 x.2))]
      exact (mul_le_of_le_one_right (hP0 x.1) (hP1 x.2)).trans (hP1 x.1)
    have hAbs : |K (p x.1) (p x.2)| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [sq_abs] at hSq
    simpa only [H,show (2:ℝ)^2 = 4 by norm_num] using hSq
  have hHJ : Integrable H (ν.prod ν) ∧ Integrable J (ν.prod ν) := by
    constructor
    · refine ⟨hH.measurable.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=4) ?_⟩
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ H x from sq_nonneg _)]
      exact hHb x
    · refine ⟨hJ.measurable.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=1) ?_⟩
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ J x from mul_nonneg (hVb x.1).1 (hVb x.2).1)]
      exact (mul_le_of_le_one_right (hVb x.1).1 (hVb x.2).2).trans (hVb x.1).2
  have hMean (x : ℝ × ℝ) : (∫ f, S (f,x) ∂μ) = σ^2*(J x+2*H x) :=
    (integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw (P x.1) (P x.2)).2
  have hI : Integrable S (μ.prod (ν.prod ν)) := by
    apply (integrable_prod_iff' hS.measurable.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x ↦
      (integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw (P x.1) (P x.2)).1),?_⟩
    have hN (f : C(unitInterval, ℝ)) (x : ℝ × ℝ) : ‖S (f,x)‖ = S (f,x) :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [hN,hMean]
    exact (hHJ.2.add (hHJ.1.const_mul 2)).const_mul _
  have hEnergy (f : C(unitInterval, ℝ)) : (∫ x, S (f,x) ∂ν.prod ν) = (unitIntervalPathEnergy f)^2 := by
    change (∫ x, (f (P x.1))^2*(f (P x.2))^2 ∂ν.prod ν) = _
    rw [integral_prod_mul (μ:=ν) (ν:=ν) (fun t ↦ (f (P t))^2) (fun t ↦ (f (P t))^2)]
    exact (pow_two _).symm
  have hE : Integrable (fun f ↦ (unitIntervalPathEnergy f)^2) μ := by
    have h := hI.integral_prod_left
    simp_rw [hEnergy] at h
    exact h
  refine ⟨hE,?_⟩
  have hSupport : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hEq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p t = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hVmean : (∫ t, V (p t) ∂ν) = 1/6 := by
    have he : (fun t ↦ V (p t)) =ᵐ[ν] V := hSupport.mono fun _ ht ↦ congrArg V (hEq ht)
    rw [integral_congr_ae he]
    exact integral_unitIntervalBridgeVarianceFactor
  have hJmean : (∫ x, J x ∂ν.prod ν) = 1/36 := by
    change (∫ x, V (p x.1)*V (p x.2) ∂ν.prod ν) = _
    rw [integral_prod_mul (μ:=ν) (ν:=ν) (fun t ↦ V (p t)) (fun t ↦ V (p t)),hVmean]
    norm_num
  have hHmean : (∫ x, H x ∂ν.prod ν) = 1/90 := by
    rw [integral_prod_symm H hHJ.1]
    have he : (fun t ↦ ∫ s, H (s,t) ∂ν) =ᵐ[ν] fun t ↦ ∫ s, K s t ^ 2 ∂ν := by
      filter_upwards [hSupport] with t ht
      apply integral_congr_ae
      filter_upwards [hSupport] with s hs
      change K (p s) (p t)^2 = K s t ^ 2
      rw [hEq hs,hEq ht]
    rw [integral_congr_ae he]
    exact integral_sq_unitIntervalBridgeCovarianceKernel
  have he : (∫ f, (unitIntervalPathEnergy f)^2 ∂μ) =
      ∫ x, σ^2*(J x+2*H x) ∂ν.prod ν := by
    simp_rw [← hEnergy]
    rw [← integral_prod _ hI,integral_prod_symm _ hI]
    simp_rw [hMean]
  rw [he,integral_const_mul]
  have hAdd : (∫ x, J x+2*H x ∂ν.prod ν) = (∫ x, J x ∂ν.prod ν)+
      (∫ x, 2*H x ∂ν.prod ν) := integral_add hHJ.2 (hHJ.1.const_mul _)
  rw [hAdd,integral_const_mul,hJmean,hHmean]
  ring

theorem integrable_sq_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    Integrable (fun x ↦ x^2) Q ∧
      (∫ x, x^2 ∂Q) = poissonSwitchVarianceRate^2/(20*(4/Real.pi)^2) := by
  intro Q
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  have hS : Continuous S := continuous_id.const_smul c
  have hE : Measurable unitIntervalPathEnergy := continuous_unitIntervalPathEnergy.measurable
  have hQ : Q = μ.map (unitIntervalPathEnergy ∘ S) := by
    change (μ.map S).map unitIntervalPathEnergy = _
    rw [Measure.map_map hE hS.measurable]
  have hC : c^2 = (4/Real.pi)⁻¹ := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]
  obtain ⟨hI,hM⟩ := integrable_energy_sq_and_integral_poissonSwitchBrownianBridgePathLaw
  rw [hQ]
  have hMeas := hE.comp hS.measurable
  have hSq : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const _
  have he (f : C(unitInterval, ℝ)) : (unitIntervalPathEnergy (S f))^2 =
      (c^2)^2*(unitIntervalPathEnergy f)^2 := by
    rw [show S f = c • f from rfl,unitIntervalPathEnergy_smul,mul_pow]
  refine ⟨(integrable_map_measure hSq.aestronglyMeasurable hMeas.aemeasurable).mpr ?_,?_⟩
  · change Integrable (fun f ↦ (unitIntervalPathEnergy (S f))^2) μ
    simp_rw [he]
    exact hI.const_mul _
  · rw [integral_map hMeas.aemeasurable hSq.aestronglyMeasurable]
    change (∫ f, (unitIntervalPathEnergy (S f))^2 ∂μ) = _
    simp_rw [he]
    change (∫ f, (unitIntervalPathEnergy f)^2 ∂μ) = poissonSwitchVarianceRate^2/20 at hM
    rw [integral_const_mul,hM,hC,inv_pow,div_mul_eq_div_div]
    ring

theorem variance_id_poissonCountNormalizedSwitchBridgeEnergyLimitLaw :
    variance id (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) =
      poissonSwitchVarianceRate^2/(45*(4/Real.pi)^2) := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
  obtain ⟨_,h₁⟩ := integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  obtain ⟨hI,h₂⟩ := integrable_sq_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hLp : MemLp (id : ℝ → ℝ) 2 Q :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hI
  change variance id Q = _
  rw [variance_eq_sub hLp]
  change (∫ x, x^2 ∂Q)-(∫ x, x ∂Q)^2 = _
  rw [h₁,h₂]
  simp only [div_mul_eq_div_div,div_pow]
  ring

end NHBandPoisson.PlanarPoissonSample
