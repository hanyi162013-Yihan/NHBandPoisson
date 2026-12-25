module

public import NHBandPoisson.UnitDyadicInterpolationLinearMap
public import NHBandPoisson.GaussianAlmostSureLimit
public import NHBandPoisson.PoissonSwitchBridgeRangeSecondMoment

/-! The entire continuous bridge law is Gaussian. Each continuous
linear readout is the limit of its Gaussian dyadic interpolations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem integrable_norm_sq_poissonSwitchBrownianBridgePathLaw :
    Integrable (fun f : C(unitInterval, ℝ) ↦ ‖f‖^2) (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let R (f : C(unitInterval, ℝ)) := (unitIntervalExtremePair f).1+(unitIntervalExtremePair f).2
  let K (p : ℝ × ℝ) := p.1+p.2
  have hK : Measurable K := measurable_fst.add measurable_snd
  have hR : Measurable R := hK.comp continuous_unitIntervalExtremePair.measurable
  have hMap : (poissonSwitchBrownianBridgeRangeLaw:Measure ℝ) = μ.map R := by
    change (μ.map unitIntervalExtremePair).map K = _
    rw [Measure.map_map hK continuous_unitIntervalExtremePair.measurable]
    rfl
  have hI : Integrable (fun f ↦ (R f)^2) μ := by
    have h := integrable_sq_poissonSwitchBrownianBridgeRangeLaw
    rw [hMap] at h
    exact h.comp_measurable hR
  refine hI.mono' (continuous_norm.pow 2).measurable.aestronglyMeasurable ?_
  have hOne : ∀ᵐ f ∂μ, f 1 = 0 := by
    change ∀ᵐ f ∂(poissonSwitchBrownianPathLaw:Measure _).map unitIntervalBridge, f 1 = 0
    exact (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
      ((ContinuousMap.measurable_eval 1) (measurableSet_singleton (0:ℝ)))).mpr
      (ae_of_all _ unitIntervalBridge_one)
  filter_upwards [hOne] with f hf
  have hUp : 0 ≤ unitIntervalSupremum f := (show f 1 ≤ _ from le_unitIntervalSupremum f 1).trans' hf.ge
  have hDown : 0 ≤ unitIntervalSupremum (-f) := by
    have h := le_unitIntervalSupremum (-f) 1
    rwa [ContinuousMap.neg_apply,hf,neg_zero] at h
  have hR0 : 0 ≤ R f := add_nonneg hUp hDown
  have hN : ‖f‖ ≤ R f := by
    apply (ContinuousMap.norm_le _ hR0).mpr
    intro t
    rw [Real.norm_eq_abs]
    change |f t| ≤ unitIntervalSupremum f+unitIntervalSupremum (-f)
    have h₁ := le_unitIntervalSupremum f t
    have h₂ := le_unitIntervalSupremum (-f) t
    rw [ContinuousMap.neg_apply] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hN 2

theorem integral_bridge_continuousLinearMap_zero (L : C(unitInterval, ℝ) →L[ℝ] ℝ) :
    (∫ f, L f ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let N (f : C(unitInterval, ℝ)) := -f
  have hN : Measurable N := continuous_neg.measurable
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  have hSym : μ.map N = μ := congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg
  have h := integral_map (μ:=μ) hN.aemeasurable hL.aestronglyMeasurable
  rw [hSym] at h
  have he : (fun f ↦ L (N f)) = fun f ↦ -(L f) := funext fun f ↦ map_neg L f
  rw [he,integral_neg] at h
  change (∫ f, L f ∂μ) = 0
  linarith

set_option maxHeartbeats 12000000 in
theorem isGaussian_poissonSwitchBrownianBridgePathLaw :
    IsGaussian (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)) := by
  apply isGaussian_of_isGaussian_map
  intro L
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let A (m : ℕ) := (L.comp (unitDyadicGridInterpolateCLM m)).comp (unitDyadicPathEvalCLM m)
  let X (m : ℕ) (f : C(unitInterval, ℝ)) := A m f
  let Y (f : C(unitInterval, ℝ)) := L f
  have hX m : Measurable (X m) := (A m).continuous.measurable
  have hY : Measurable Y := L.continuous.measurable
  have hG (m : ℕ) : HasGaussianLaw (X m) μ := by
    let t := unitDyadicGrid m
    let E := poissonInterpolatedSwitchPathEval t
    have hE : HasGaussianLaw E μ := ⟨(continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable,
      (poissonSwitchBrownianBridgePathLaw_gaussian_marginal t (monotone_unitDyadicGrid m)
        (unitDyadicGrid_zero m) (unitDyadicGrid_last m)).1⟩
    exact hE.map_fun (L.comp (unitDyadicGridInterpolateCLM m))
  have hM (m : ℕ) : (∫ f, X m f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero (A m)
  have hPoint (f : C(unitInterval, ℝ)) : Tendsto (fun m ↦ X m f) atTop (𝓝 (Y f)) :=
    (L.continuous.tendsto f).comp (tendsto_unitDyadicGridInterpolateCLM_eval f)
  have hV :
      Tendsto (fun m ↦ variance (X m) μ) atTop (𝓝 (∫ f, (Y f)^2 ∂μ)) := by
    have he (m : ℕ) : variance (X m) μ = ∫ f, (X m f)^2 ∂μ := by
      rw [variance_eq_integral (hX m).aemeasurable,hM]
      simp only [sub_zero]
    simp_rw [he]
    let B (f : C(unitInterval, ℝ)) := ‖L‖^2*‖f‖^2
    have hB : Integrable B μ := integrable_norm_sq_poissonSwitchBrownianBridgePathLaw.const_mul _
    refine tendsto_integral_of_dominated_convergence B (fun m ↦ ((hX m).pow_const 2).aestronglyMeasurable)
      hB (fun m ↦ ae_of_all _ ?_) (ae_of_all _ (fun f ↦ (hPoint f).pow 2))
    intro f
    have hL : |X m f| ≤ ‖L‖*‖f‖ := by
      change ‖L (unitDyadicGridInterpolateCLM m (unitDyadicPathEvalCLM m f))‖ ≤ _
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_unitDyadicGridInterpolateCLM_le _ _).trans (norm_unitDyadicPathEvalCLM_le _ _)) (norm_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (X m f)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hL 2).trans_eq (mul_pow _ _ _)
  exact (hasGaussianLaw_of_ae_tendsto_of_variance_tendsto μ hG hX hY hM (ae_of_all _ hPoint) hV).isGaussian_map

end NHBandPoisson.PlanarPoissonSample
