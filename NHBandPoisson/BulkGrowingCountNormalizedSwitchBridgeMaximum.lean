module

public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridge
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeMaximum

/-! The periodic and open matrix views have a shared limit for the
absolute discrepancy of their empirical switch proportions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCountNormalizedRawSwitchBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹*bandJointRawSwitchBridgeMaximum s z r A v

theorem bandJointCountNormalizedRawSwitchBridgeMaximum_eq_csSup {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointCountNormalizedRawSwitchBridgeMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ |bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t|) := by
  obtain ⟨M,hM⟩ := exists_abs_unitIntervalBridgeProfile_bound
    (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin)
  let c := (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hUpper : BddAbove (range fun t : unitInterval ↦ |bandJointRawSwitchBridgeProfile s z r A v t|) :=
    ⟨M,by rintro _ ⟨t,rfl⟩; exact hM t⟩
  rw [bandJointCountNormalizedRawSwitchBridgeMaximum,bandJointRawSwitchBridgeMaximum_eq_csSup _ _ _ _ _ hFin]
  change c*sSup (range fun t : unitInterval ↦ |bandJointRawSwitchBridgeProfile s z r A v t|) =
    sSup (range fun t : unitInterval ↦ |c*bandJointRawSwitchBridgeProfile s z r A v t|)
  simp only [abs_mul,abs_of_nonneg hc]
  exact mul_csSup_range_of_nonneg hc hUpper

theorem measurable_bandJointCountNormalizedRawSwitchBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedRawSwitchBridgeMaximum (W:=W) (L:=L) s z r) :=
  measurable_coord_invSqrt_mul_observation (measurable_bandJointRawSwitchBridgeMaximum s z r)
    (measurable_bandSwitchCountRealRate s z r)

def bandJointCountNormalizedRawSwitchBridgeMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedRawSwitchBridgeMaximum s z r)

def poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw.map (fun (x : ℝ) (_ : Bool) ↦ x)

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_bandGrowingCountNormalizedRawSwitchBridgeMaximumLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicAbsSup (unitIntervalBridgeProfile (g v))
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := ‖unitIntervalBridge f‖
  let d (x : ℝ) (_ : Bool) := x
  let k (x : ℝ) := (Real.sqrt (4/Real.pi))⁻¹*x
  let K (f : Bool → ℝ) (v : Bool) := k (f v)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := hd.comp (continuous_norm.comp continuous_unitIntervalBridge)
  have hK : Continuous K := continuous_pi fun v ↦ continuous_const.mul (continuous_apply v)
  have hk : Measurable k := measurable_id.const_mul _
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchBridgeMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    exact lt_of_le_of_lt (dist_switchBridgeMaximum_readout_le (by positivity)
      (fun v t ↦ (hg v t).le)) (by linarith)
  have hEq : (poissonSwitchBrownianPathLaw.map T).map K = poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    change (μ.map T).map K = ((((μ.map unitIntervalBridge).map norm).map k).map d)
    rw [Measure.map_map hK.measurable hT.measurable,
      Measure.map_map continuous_norm.measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map hk (continuous_norm.comp continuous_unitIntervalBridge).measurable,
      Measure.map_map hd.measurable (hk.comp (continuous_norm.comp continuous_unitIntervalBridge).measurable)]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

theorem poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw_eval (v : Bool) :
    poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw.map (fun g ↦ g v) =
      poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw : Measure ℝ)
  let d (x : ℝ) (_ : Bool) := x
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  change (μ.map d).map (fun g : Bool → ℝ ↦ g v) = μ
  rw [Measure.map_map (measurable_pi_apply v) hd]
  exact Measure.map_id

theorem tendsto_measureReal_bandCountNormalizedRawSwitchBridgeMaximum_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw))
    (v : Bool) (a : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      {A | a < bandJointCountNormalizedRawSwitchBridgeMaximum (s n) (z n) (r n) A v})
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeKolmogorovTail a)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeMaximumLaw_eval] at h
  rw [← measureReal_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null h
    (measure_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_singleton a)).congr fun n ↦ ?_
  let R := bandJointCountNormalizedRawSwitchBridgeMaximum (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointCountNormalizedRawSwitchBridgeMaximum _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ ↦ g v)).real (Ioi a) = μ.real {A | a < R A v}
  rw [Measure.map_map (measurable_pi_apply v) hR]
  exact congrArg ENNReal.toReal (Measure.map_apply ((measurable_pi_apply v).comp hR) measurableSet_Ioi)

end NHBandPoisson
