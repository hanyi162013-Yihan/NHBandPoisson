module

public import NHBandPoisson.PoissonRawSwitchBridgeRangeTailBound
public import NHBandPoisson.PoissonSwitchBridgeRangeSecondMoment
public import NHBandPoisson.NonnegativeTailMomentConvergence

/-! The uniform inverse-fourth tail upgrades Poisson range convergence
to convergence of its first and second moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonRawSwitchBridgeRange_nonneg (n : ℕ) (p : State) :
    0 ≤ poissonRawSwitchBridgeRange n p :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem tendsto_poissonRawSwitchBridgeRange_first_two_moments :
    Tendsto (fun n ↦ ∫ p, poissonRawSwitchBridgeRange n p ∂law) atTop
      (𝓝 (Real.sqrt (Real.pi*poissonSwitchVarianceRate/2))) ∧
    Tendsto (fun n ↦ ∫ p, (poissonRawSwitchBridgeRange n p)^2 ∂law) atTop
      (𝓝 (poissonSwitchVarianceRate*Real.pi^2/6)) := by
  obtain ⟨K,hK,hB⟩ := exists_measureReal_poissonRawSwitchBridgeRange_gt_le
  let Q := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  have h :=
    tendsto_integral_and_sq_of_tendsto_nonnegative_tails_of_invFourth law Q
      (Y:=poissonRawSwitchBridgeRange) (X:=id)
      (fun n ↦ (measurable_poissonRawSwitchBridgeRange n).aemeasurable) measurable_id.aemeasurable
      (fun n ↦ ae_of_all _ (poissonRawSwitchBridgeRange_nonneg n))
      (ae_poissonSwitchBrownianBridgeRangeLaw_pos.mono fun _ h ↦ h.le) hK hB
      (fun t _ ↦ by
        rw [show Q.real {x : ℝ | t < id x} = poissonSwitchBridgeKuiperTail t from
          measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi t]
        exact tendsto_measureReal_poissonRawSwitchBridgeRange_gt t)
  simpa only [Q,id_eq,integral_id_poissonSwitchBrownianBridgeRangeLaw,integral_sq_poissonSwitchBrownianBridgeRangeLaw] using h

end NHBandPoisson.PlanarPoissonSample
