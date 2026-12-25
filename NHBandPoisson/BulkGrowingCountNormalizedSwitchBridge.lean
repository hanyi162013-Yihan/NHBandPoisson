module

public import NHBandPoisson.BulkGrowingRawSwitchBridgeUpperMaximum
public import NHBandPoisson.BulkGrowingCountNormalizedSwitchReadout

/-! Each matrix view may normalize by its own observed total count.
The joint upper maximum retains the common rescaled bridge law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCountNormalizedRawSwitchBridgeProfile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) : ℝ :=
  (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹*bandJointRawSwitchBridgeProfile s z r A v t

theorem bandJointCountNormalizedRawSwitchBridgeProfile_eq {W L : ℕ}
    (s : ℝ) (z : ℂ) {r : ℕ} (A : BandMatrix W L) (v : Bool) (t : unitInterval)
    (hr : 0 < r) (hN : 0 < bandSegmentSwitchCountAtNat s z r A v) :
    bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t =
      Real.sqrt (bandSegmentSwitchCountAtNat s z r A v)*
        (((bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) (cutPairView A v)).ncard:ℝ)/
          bandSegmentSwitchCountAtNat s z r A v-(t:ℝ)) := by
  rw [bandJointCountNormalizedRawSwitchBridgeProfile,bandJointRawSwitchBridgeProfile_eq]
  exact observedCount_invSqrt_mul_bridge_eq hN (by exact_mod_cast hr) _ _

def bandJointCountNormalizedRawSwitchBridgeUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹*bandJointRawSwitchBridgeUpperMaximum s z r A v

theorem bandJointCountNormalizedRawSwitchBridgeUpperMaximum_eq_csSup {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointCountNormalizedRawSwitchBridgeUpperMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t) := by
  have hB := exists_abs_unitIntervalBridgeProfile_bound
    (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin)
  change ∃ M : ℝ, ∀ t : unitInterval, |bandJointRawSwitchBridgeProfile s z r A v t| ≤ M at hB
  obtain ⟨M,hM⟩ := hB
  have hUpper : BddAbove (range fun t : unitInterval ↦ bandJointRawSwitchBridgeProfile s z r A v t) :=
    ⟨M,by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (hM t)⟩
  rw [bandJointCountNormalizedRawSwitchBridgeUpperMaximum,bandJointRawSwitchBridgeUpperMaximum_eq_csSup _ _ _ _ _ hFin]
  exact mul_csSup_range_of_nonneg (by positivity) hUpper

theorem measurable_bandJointCountNormalizedRawSwitchBridgeUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedRawSwitchBridgeUpperMaximum (W:=W) (L:=L) s z r) :=
  measurable_coord_invSqrt_mul_observation (measurable_bandJointRawSwitchBridgeUpperMaximum s z r)
    (measurable_bandSwitchCountRealRate s z r)

def bandJointCountNormalizedRawSwitchBridgeUpperMaximumLaw {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedRawSwitchBridgeUpperMaximum s z r)

def poissonDiagonalCountNormalizedSwitchBridgeUpperMaximumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonCountNormalizedRawSwitchBridgeUpperMaximumLimitLaw.map (fun (x : ℝ) (_ : Bool) ↦ x)

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingCountNormalizedRawSwitchBridgeUpperMaximumLaw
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
      Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeUpperMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeUpperMaximumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicUpperMaximum (unitIntervalBridgeProfile (g v))
  let d (x : ℝ) (_ : Bool) := x
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := unitIntervalSupremum (unitIntervalBridge f)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := hd.comp (continuous_unitIntervalSupremum.comp continuous_unitIntervalBridge)
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    apply lt_of_le_of_lt ((dist_pi_le_iff (show 0 ≤ 2*(ε/4) by positivity)).mpr fun v ↦ ?_) (by linarith)
    rw [dist_comm,Real.dist_eq]
    exact abs_unitDyadicUpperMaximum_bridgeProfile_sub_le (by positivity) (fun t ↦ (hg v t).le)
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchBridgeUpperMaximum _ _ _
  let c := 4/Real.pi
  let K (f : Bool → ℝ) (v : Bool) := (Real.sqrt c)⁻¹*f v
  have hK : Continuous K := continuous_pi fun v ↦ continuous_const.mul (continuous_apply v)
  have hEq : (poissonSwitchBrownianPathLaw.map T).map K = poissonDiagonalCountNormalizedSwitchBridgeUpperMaximumLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
    let b := unitIntervalBridge
    let U := unitIntervalSupremum
    let k (x : ℝ) := (Real.sqrt c)⁻¹*x
    have hk : Measurable k := measurable_id.const_mul _
    change (μ.map T).map K = ((((μ.map b).map U).map k).map d)
    rw [Measure.map_map hK.measurable hT.measurable,
      Measure.map_map continuous_unitIntervalSupremum.measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map hk (continuous_unitIntervalSupremum.comp continuous_unitIntervalBridge).measurable,
      Measure.map_map hd.measurable (hk.comp (continuous_unitIntervalSupremum.comp continuous_unitIntervalBridge).measurable)]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
