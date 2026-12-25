module

public import NHBandPoisson.PoissonSwitchBridgeEnergyDerivativeChain
public import NHBandPoisson.RealDensityDerivativeSupport
public import NHBandPoisson.PoissonSwitchBridgeEnergyMeanCorrectedLaplace

/-! Each fixed derivative order has common bounds for all longer partial
sums and for the full bridge law. Coupling the omitted shifts gives
pointwise and integrated convergence at the omitted-mean scale. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3700000 in
theorem exists_poissonSwitchBridgeEnergy_density_derivativeChains (m : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    ∃ D : RealDensityDerivativeChain (μ.map unitIntervalPathEnergy) m,
      ∀ N : ℕ, 4+2*m ≤ N →
        ∃ DN : RealDensityDerivativeChain (μ.map (poissonSwitchBridgeEnergyPartialSum N)) m,
          ∀ j ≤ m, DN.bound j = D.bound j ∧
            (∀ t, |DN.value j t-D.value j t| ≤ D.bound j*poissonSwitchBridgeEnergyOmittedMean N) ∧
            (∫ t, |DN.value j t-D.value j t|) ≤ D.bound j*poissonSwitchBridgeEnergyOmittedMean N := by
  intro μ
  let Ω := C(unitInterval, ℝ)
  let n := 4+2*m
  let X := poissonSwitchBridgeEnergyPartialSum n
  let D₀ := poissonSwitchBridgeEnergyPartialSumDerivativeChain m
  let E := unitIntervalPathEnergy
  let Z (f : Ω) := E f-X f
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum n).measurable
  have hZ : Measurable Z := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hIndZ : IndepFun X Z μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder n
  have hE : (fun f ↦ X f+Z f) = E := by funext f; unfold Z; ring
  let D := (D₀.add_indepFun hX hZ hIndZ).congr (congrArg (fun f ↦ μ.map f) hE)
  refine ⟨D,?_⟩
  intro N hN
  let Y (f : Ω) := poissonSwitchBridgeEnergyPartialSum N f-X f
  let R (f : Ω) := E f-poissonSwitchBridgeEnergyPartialSum N f
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub hX
  have hIndY : IndepFun X Y μ := by
    have h := indepFun_poissonSwitchBridgeEnergyPartialSum_block n (N-n)
    rwa [Nat.add_sub_of_le hN] at h
  have hYEq : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum N := by
    funext f
    unfold Y
    ring
  let DN := (D₀.add_indepFun hX hY hIndY).congr (congrArg (fun f ↦ μ.map f) hYEq)
  have hR : Integrable R μ :=
    (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).1.integrable (by norm_num)
  have hR₀ (f : Ω) : 0 ≤ R f := sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
  have hm : (∫ f, R f ∂μ) = poissonSwitchBridgeEnergyOmittedMean N :=
    integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  have he (f : Ω) : |Y f-Z f| = R f := by
    rw [show Y f-Z f = -R f by unfold Y Z R; ring,abs_neg,abs_of_nonneg (hR₀ f)]
  have habs : Integrable (fun f ↦ |Y f-Z f|) μ := by
    simp_rw [he]
    exact hR
  refine ⟨DN,fun j hj ↦ ⟨rfl,?_,?_⟩⟩
  · intro t
    let F := D₀.value j
    let K := D₀.bound j
    have hB : DensityDerivativeBounds F K := D₀.bounds j hj
    have hYI := hB.integrable_shift_value μ hY t
    have hZI := hB.integrable_shift_value μ hZ t
    change |(∫ f, F (t-Y f) ∂μ)-(∫ f, F (t-Z f) ∂μ)| ≤ K*poissonSwitchBridgeEnergyOmittedMean N
    rw [← integral_sub hYI hZI,← hm,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans <|
      integral_mono (hYI.sub hZI).abs (hR.const_mul K) fun f ↦ ?_
    have hd : (t-Y f)-(t-Z f) = R f := by unfold Y Z R; ring
    simpa only [hd,abs_of_nonneg (hR₀ f),Pi.sub_apply] using hB.lipschitz (t-Y f) (t-Z f)
  · have h := (D₀.bounds j hj).translation.integral_abs_shift_sub_le μ hY hZ habs
    simp_rw [he,hm] at h
    exact h

end NHBandPoisson.PlanarPoissonSample
