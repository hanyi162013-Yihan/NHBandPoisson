module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoGammaExactTail
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedTail

/-! The exact threshold formula commutes with deterministic count scaling. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem toMeasure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_map_raw :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ) =
      (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).map (fun t ↦ (4/Real.pi)⁻¹*t) := by
  rw [poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy]
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (4/Real.pi)⁻¹
  change μ.map (fun f ↦ c*unitIntervalPathEnergy f) = (μ.map unitIntervalPathEnergy).map (fun t ↦ c*t)
  have hC : Measurable (fun t : ℝ ↦ c*t) := measurable_id.const_mul c
  rw [Measure.map_map hC continuous_unitIntervalPathEnergy.measurable]
  rfl

theorem toMeasure_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_map_raw
    (N : ℕ) (R : ProbabilityMeasure ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ) =
      (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ).map (fun t ↦ (4/Real.pi)⁻¹*t) := by
  let c := (4/Real.pi)⁻¹
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (R : Measure ℝ)
  let X := poissonSwitchBridgeEnergyPartialSum N
  let T (p : C(unitInterval, ℝ) × ℝ) := X p.1+p.2
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hT : Measurable T := (hX.comp measurable_fst).add measurable_snd
  have hQ : (μ.prod ν).map T = (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ) := by
    have h := map_prod_add_withShift_eq μ ν hX (measurable_id : Measurable (id : ℝ → ℝ)) 0
    rw [Measure.map_id] at h
    simpa only [zero_add,id_eq] using h.trans (by rfl :
      ((μ.map X).prod ν).map (fun p ↦ 0+p.1+p.2) = _)
  change (μ.prod ν).map (fun p ↦ c*T p) =
    (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ).map (fun t ↦ c*t)
  have hC : Measurable (fun t : ℝ ↦ c*t) := measurable_id.const_mul c
  rw [← hQ,Measure.map_map hC hT]
  rfl

theorem measureReal_normalized_tail_pair_eq_raw_with_remainder (N : ℕ) (R : ProbabilityMeasure ℝ) (x : ℝ) :
    let s := x/(4/Real.pi)⁻¹
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Ioi s) ∧
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) =
      (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ).real (Ioi s) := by
  intro s
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  rw [toMeasure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_map_raw,
    toMeasure_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_map_raw]
  constructor
  · have h := measureReal_map_pos_mul_Ioi (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
      (measurable_id : Measurable (id : ℝ → ℝ)) hc x
    simpa only [id_eq,Measure.map_id] using h
  · have h := measureReal_map_pos_mul_Ioi (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ)
      (measurable_id : Measurable (id : ℝ → ℝ)) hc x
    simpa only [id_eq,Measure.map_id] using h

theorem integrable_normalized_tail_sub_with_remainder (N : ℕ) (R : ProbabilityMeasure ℝ)
    (hR : ∀ᵐ x ∂(R : Measure ℝ), 0 ≤ x) (hI : Integrable id (R : Measure ℝ)) :
    Integrable (fun x ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
      (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x)) := by
  let c := (4/Real.pi)⁻¹
  let U (t : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Ioi t)-
    (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ).real (Ioi t)
  have hc : 0 < c := by unfold c; positivity
  have hU : Integrable U := integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg (ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg N R hR)
    integrable_id_poissonSwitchBridgeEnergyRawLaw (integrable_id_poissonSwitchBridgeEnergyRawLawWithRemainder N R hI)
  convert hU.comp_mul_left' (inv_ne_zero hc.ne') using 1
  funext x
  obtain ⟨hP,hQ⟩ := measureReal_normalized_tail_pair_eq_raw_with_remainder N R x
  rw [hP,hQ]
  change U (x/c) = _
  rw [div_eq_inv_mul]

theorem measureReal_normalized_twoGamma_tail_pair_eq_raw (N : ℕ) (x : ℝ) :
    let s := x/(4/Real.pi)⁻¹
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Ioi s) ∧
    (poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ).real (Ioi x) =
      (poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ).real (Ioi s) :=
  measureReal_normalized_tail_pair_eq_raw_with_remainder N (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N) x

theorem measureReal_poissonCountNormalizedSwitchBridgeEnergy_sub_twoGammaLaw
    (N : ℕ)
    (D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5)
    (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) 5)
    (x : ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
      (poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ).real (Ioi x) =
        -((32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N)*
          (DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N)).value
            5 (x/(4/Real.pi)⁻¹) := by
  obtain ⟨hP,hQ⟩ := measureReal_normalized_twoGamma_tail_pair_eq_raw N x
  rw [hP,hQ]
  exact measureReal_poissonSwitchBridgeEnergyRawLaw_sub_twoGammaRawLaw N D DN _

end NHBandPoisson.PlanarPoissonSample
