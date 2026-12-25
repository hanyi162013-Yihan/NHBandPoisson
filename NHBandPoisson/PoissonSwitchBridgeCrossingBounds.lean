module

public import NHBandPoisson.PoissonSwitchBrownianEndpointBand

/-! Independence of the bridge and endpoint lets us compare bridge
crossings to reflected Brownian crossings with a small endpoint. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 8000000 in
theorem poissonSwitchBridgeCrossing_endpoint_band_bounds {a ε : ℝ} (hε : 0 < ε) (hA : 2*ε ≤ a) :
    let G := (poissonSwitchGaussianLimitLaw:Measure ℝ)
    let B := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a)
    G.real (Ioc (2*a+ε) (2*a+3*ε)) ≤ G.real (Ioc (-ε) ε)*B ∧
      G.real (Ioc (-ε) ε)*B ≤ G.real (Ioc (2*a-3*ε) (2*a-ε)) := by
  intro G B
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let E := pathEndpointWindow (-ε) ε
  let H := unitIntervalBridge ⁻¹' pathAbove a
  have hBand : Q.real E = G.real (Ioc (-ε) ε) := by
    have h := congrArg (fun P : ProbabilityMeasure ℝ ↦ (P:Measure ℝ) (Ioc (-ε) ε))
      poissonSwitchBrownianPathLaw_eval_one
    change Q.map (fun f : C(unitInterval, ℝ) ↦ f 1) (Ioc (-ε) ε) = G (Ioc (-ε) ε) at h
    rw [Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Ioc] at h
    exact congrArg ENNReal.toReal h
  have hB : Q.real H = B := by
    change Q.real H = (Q.map unitIntervalBridge).real (pathAbove a)
    exact (congrArg ENNReal.toReal (Measure.map_apply continuous_unitIntervalBridge.measurable
      (measurableSet_pathAbove a))).symm
  have hProduct : Q.real (E ∩ H) = G.real (Ioc (-ε) ε)*B := by
    have hI := indepFun_poissonSwitchBrownianEndpoint_bridge.measure_inter_preimage_eq_mul
      (Ioc (-ε) ε) (pathAbove a) measurableSet_Ioc (measurableSet_pathAbove a)
    change Q (E ∩ H) = Q E*Q H at hI
    have h := congrArg ENNReal.toReal hI
    rw [ENNReal.toReal_mul] at h
    change Q.real (E ∩ H) = Q.real E*Q.real H at h
    rwa [hBand,hB] at h
  have hShift (f : C(unitInterval, ℝ)) (hf : f ∈ E) (t : unitInterval) :
      -ε ≤ (t:ℝ)*f 1 ∧ (t:ℝ)*f 1 ≤ ε := by
    have hF : -ε < f 1 ∧ f 1 ≤ ε := hf
    constructor
    · have h := mul_le_mul_of_nonneg_left hF.1.le t.2.1
      have hT := mul_le_mul_of_nonpos_right t.2.2 (show -ε ≤ (0:ℝ) by linarith)
      linarith
    · exact (mul_le_mul_of_nonneg_left hF.2 t.2.1).trans (mul_le_of_le_one_left hε.le t.2.2)
  have hLower : pathAbove (a+ε) ∩ E ⊆ E ∩ H := by
    rintro f ⟨⟨t,ht⟩,hf⟩
    refine ⟨hf,⟨t,?_⟩⟩
    change a < unitIntervalBridge f t
    rw [unitIntervalBridge_apply]
    linarith [(hShift f hf t).2]
  have hUpper : E ∩ H ⊆ pathAbove (a-ε) ∩ E := by
    rintro f ⟨hf,⟨t,ht⟩⟩
    refine ⟨⟨t,?_⟩,hf⟩
    change a < unitIntervalBridge f t at ht
    rw [unitIntervalBridge_apply] at ht
    linarith [(hShift f hf t).1]
  have hA₁ : 0 ≤ a+ε := by linarith
  have hA₂ : 0 ≤ a-ε := by linarith
  have hN : -ε ≤ ε := by linarith
  have hLo := measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_window
    hA₁ hN (show ε ≤ a+ε by linarith)
  have hHi := measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_window
    hA₂ hN (show ε ≤ a-ε by linarith)
  change Q.real (pathAbove (a+ε) ∩ E) = G.real (Ioc (2*(a+ε)-ε) (2*(a+ε)-(-ε))) at hLo
  change Q.real (pathAbove (a-ε) ∩ E) = G.real (Ioc (2*(a-ε)-ε) (2*(a-ε)-(-ε))) at hHi
  rw [show 2*(a+ε)-ε = 2*a+ε by ring, show 2*(a+ε)-(-ε) = 2*a+3*ε by ring] at hLo
  rw [show 2*(a-ε)-ε = 2*a-3*ε by ring, show 2*(a-ε)-(-ε) = 2*a-ε by ring] at hHi
  rw [← hProduct,← hLo,← hHi]
  exact ⟨measureReal_mono hLower,measureReal_mono hUpper⟩

end NHBandPoisson.PlanarPoissonSample
