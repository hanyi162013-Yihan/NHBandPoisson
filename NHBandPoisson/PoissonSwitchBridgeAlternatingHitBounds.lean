module

public import NHBandPoisson.PoissonSwitchBrownianAlternatingHits
public import NHBandPoisson.PoissonSwitchBrownianSignSymmetry

/-! On a narrow endpoint band, subtracting the linear endpoint
interpolation perturbs every crossing height by at most the band radius. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem unitIntervalBridge_error_on_endpointBand {ε : ℝ}
    {f : C(unitInterval, ℝ)} (h : f ∈ unitIntervalEndpointBand 0 ε)
    (t : unitInterval) : |f t-unitIntervalBridge f t| ≤ ε := by
  change |f 1-0| < ε at h
  rw [sub_zero] at h
  rw [unitIntervalBridge_apply,show f t-(f t-(t:ℝ)*f 1) = (t:ℝ)*f 1 by ring,
    abs_mul,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans h.le

def bridgeAlternatingEndpointCenter (c a : ℝ) (n : ℕ) : ℝ :=
  c+2*(n:ℝ)*a+(-1:ℝ)^n*(-c)

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBridgeAlternatingHits_endpoint_band_bounds_center {a c ε : ℝ}
    (hε : 0 < ε) (ha : 2*ε+|c| ≤ a) (n : ℕ) :
    let G := (poissonSwitchGaussianLimitLaw : Measure ℝ)
    let B := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a c n true)
    G.real (Ioo (bridgeAlternatingEndpointCenter c (a+ε) n-ε) (bridgeAlternatingEndpointCenter c (a+ε) n+ε)) ≤ G.real (Ioo (-ε) ε)*B ∧
      G.real (Ioo (-ε) ε)*B ≤ G.real (Ioo (bridgeAlternatingEndpointCenter c (a-ε) n-ε) (bridgeAlternatingEndpointCenter c (a-ε) n+ε)) := by
  intro G B
  let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let E := unitIntervalEndpointBand 0 ε
  let A := unitIntervalAlternatingHitSet a c n true
  let H := unitIntervalBridge ⁻¹' A
  have hMeas : MeasurableSet A := (isClosed_unitIntervalAlternatingHitSet _ _ _ _).measurableSet
  have hBand : Q.real E = G.real (Ioo (-ε) ε) := by
    simpa only [zero_sub,zero_add] using measureReal_poissonSwitchBrownianPathLaw_endpointBand 0 ε
  have hBridge : Q.real H = B := by
    change Q.real H = (Q.map unitIntervalBridge).real A
    exact (congrArg ENNReal.toReal
      (Measure.map_apply continuous_unitIntervalBridge.measurable hMeas)).symm
  have hProduct : Q.real (E ∩ H) = G.real (Ioo (-ε) ε)*B := by
    have hI := indepFun_poissonSwitchBrownianEndpoint_bridge.measure_inter_preimage_eq_mul
      (Ioo (-ε) ε) A measurableSet_Ioo hMeas
    have hE : E = (fun f : C(unitInterval, ℝ) ↦ f 1) ⁻¹' Ioo (-ε) ε := by
      simpa only [zero_sub,zero_add] using unitIntervalEndpointBand_eq_preimage 0 ε
    change Q (((fun f : C(unitInterval, ℝ) ↦ f 1) ⁻¹' Ioo (-ε) ε) ∩ H) =
      Q ((fun f : C(unitInterval, ℝ) ↦ f 1) ⁻¹' Ioo (-ε) ε)*Q H at hI
    rw [← hE] at hI
    have h := congrArg ENNReal.toReal hI
    rw [ENNReal.toReal_mul] at h
    change Q.real (E ∩ H) = Q.real E*Q.real H at h
    rwa [hBand,hBridge] at h
  have hLower : unitIntervalAlternatingHitSet (a+ε) c n true ∩ E ⊆ E ∩ H := by
    rintro f ⟨hHit,hE⟩
    exact ⟨hE,unitIntervalAlternatingHitsFrom_of_uniform_error le_rfl
      (unitIntervalBridge_error_on_endpointBand hE) hHit⟩
  have hUpper : E ∩ H ⊆ unitIntervalAlternatingHitSet (a-ε) c n true ∩ E := by
    rintro f ⟨hE,hHit⟩
    refine ⟨unitIntervalAlternatingHitsFrom_of_uniform_error (ε:=ε) (a:=a) (b:=a-ε)
      (by linarith) (fun t ↦ ?_) hHit,hE⟩
    rw [abs_sub_comm]
    exact unitIntervalBridge_error_on_endpointBand hE t
  have hL := measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_offset
    (c:=c) (d:=-c) (show 0 < a+ε by linarith [abs_nonneg c])
    (show 0 ≤ c+(a+ε) by linarith [neg_le_abs c])
    (show ε ≤ (a+ε)-|(-c)| by rw [abs_neg]; linarith) n
  have hU := measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_offset
    (c:=c) (d:=-c) (show 0 < a-ε by linarith [abs_nonneg c])
    (show 0 ≤ c+(a-ε) by linarith [neg_le_abs c])
    (show ε ≤ (a-ε)-|(-c)| by rw [abs_neg]; linarith) n
  simp only [add_neg_cancel,measureReal_poissonSwitchBrownianPathLaw_endpointBand] at hL hU
  unfold bridgeAlternatingEndpointCenter
  rw [← hL,← hU,← hProduct]
  exact ⟨measureReal_mono hLower,measureReal_mono hUpper⟩

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBridgeAlternatingHits_endpoint_band_bounds {a ε : ℝ}
    (hε : 0 < ε) (ha : 2*ε ≤ a) (n : ℕ) :
    let G := (poissonSwitchGaussianLimitLaw : Measure ℝ)
    let B := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).real
      (unitIntervalAlternatingHitSet a 0 n true)
    G.real (Ioo (2*(n:ℝ)*(a+ε)-ε) (2*(n:ℝ)*(a+ε)+ε)) ≤ G.real (Ioo (-ε) ε)*B ∧
      G.real (Ioo (-ε) ε)*B ≤ G.real (Ioo (2*(n:ℝ)*(a-ε)-ε) (2*(n:ℝ)*(a-ε)+ε)) := by
  simpa only [bridgeAlternatingEndpointCenter,neg_zero,mul_zero,zero_add,add_zero] using
    poissonSwitchBridgeAlternatingHits_endpoint_band_bounds_center (c:=0) hε
      (by simpa only [abs_zero,add_zero] using ha) n

theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_eq_up_neg_center
    (a c : ℝ) (n : ℕ) :
    let Q := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a c n false) = Q.real (unitIntervalAlternatingHitSet a (-c) n true) := by
  intro Q
  let N (f : C(unitInterval, ℝ)) := -f
  let A := unitIntervalAlternatingHitSet a (-c) n true
  have hN : MeasurePreserving N Q Q :=
    ⟨continuous_neg.measurable,congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg⟩
  have he : N ⁻¹' A = unitIntervalAlternatingHitSet a c n false := by
    ext f
    change unitIntervalAlternatingHitsFrom a (-c) (-f) n true 0 ↔
      unitIntervalAlternatingHitsFrom a c f n false 0
    simpa only [neg_neg,Bool.not_true] using unitIntervalAlternatingHitsFrom_neg_center a (-c) f n true 0
  rw [← he]
  exact hN.measureReal_preimage (isClosed_unitIntervalAlternatingHitSet _ _ _ _).measurableSet.nullMeasurableSet

theorem measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_eq_up
    (a : ℝ) (n : ℕ) :
    let Q := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a 0 n false) = Q.real (unitIntervalAlternatingHitSet a 0 n true) := by
  simpa only [neg_zero] using
    measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits_down_eq_up_neg_center a 0 n

end NHBandPoisson.PlanarPoissonSample
