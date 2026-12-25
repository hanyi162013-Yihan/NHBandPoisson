module

public import NHBandPoisson.BulkGrowingRawSwitchBridgeExtremePair
public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridge
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeExtremePair

/-! Normalizing each matrix view by its observed total count yields
the same scaled joint law of the two signed extrema. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCountNormalizedRawSwitchBridgeExtremePair {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ × ℝ :=
  (Real.sqrt (bandSwitchCountRealRate s z r A v))⁻¹ • bandJointRawSwitchBridgeExtremePair s z r A v

theorem bandJointCountNormalizedRawSwitchBridgeExtremePair_eq_csSup {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v =
      (sSup (range fun t ↦ bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t),
        sSup (range fun t ↦ -bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t)) := by
  rw [bandJointCountNormalizedRawSwitchBridgeExtremePair,
    bandJointRawSwitchBridgeExtremePair_eq_csSup _ _ _ _ _ hFin]
  exact smul_extremePair_csSup_eq (by positivity)
    (exists_abs_unitIntervalBridgeProfile_bound (exists_abs_bandJointRawCenteredSwitchProfile_bound _ _ _ _ _ hFin))

theorem measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedRawSwitchBridgeExtremePair (W:=W) (L:=L) s z r) :=
  measurable_coord_invSqrt_smul_observation (measurable_bandJointRawSwitchBridgeExtremePair s z r)
    (measurable_bandSwitchCountRealRate s z r)

def bandJointCountNormalizedRawSwitchBridgeExtremePairLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ × ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair s z r)

def poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw : ProbabilityMeasure (Bool → ℝ × ℝ) :=
  poissonCountNormalizedSwitchBridgeExtremePairLimitLaw.map (fun (x : ℝ × ℝ) (_ : Bool) ↦ x)

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_bandGrowingCountNormalizedRawSwitchBridgeExtremePairLaw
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
      Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicExtremePair (unitIntervalBridgeProfile (g v))
  let d (x : ℝ × ℝ) (_ : Bool) := x
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := unitIntervalExtremePair (unitIntervalBridge f)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := hd.comp (continuous_unitIntervalExtremePair.comp continuous_unitIntervalBridge)
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchBridgeExtremePair _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    exact lt_of_le_of_lt (dist_switchBridgeExtremePair_readout_le (by positivity)
      (fun v t ↦ (hg v t).le)) (by linarith)
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let k (x : ℝ × ℝ) := c • x
  let K (f : Bool → ℝ × ℝ) (v : Bool) := k (f v)
  have hk : Continuous k := continuous_id.const_smul c
  have hK : Continuous K := continuous_pi fun v ↦ hk.comp (continuous_apply v)
  have hEq : (poissonSwitchBrownianPathLaw.map T).map K =
      poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    change (μ.map T).map K = ((((μ.map unitIntervalBridge).map unitIntervalExtremePair).map k).map d)
    rw [Measure.map_map hK.measurable hT.measurable,
      Measure.map_map continuous_unitIntervalExtremePair.measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map hk.measurable (continuous_unitIntervalExtremePair.comp continuous_unitIntervalBridge).measurable,
      Measure.map_map hd.measurable (hk.comp (continuous_unitIntervalExtremePair.comp continuous_unitIntervalBridge)).measurable]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingCountNormalizedRawSwitchReadoutLaw_smul R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

theorem poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval (v : Bool) :
    poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map (fun g ↦ g v) =
      poissonCountNormalizedSwitchBridgeExtremePairLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonCountNormalizedSwitchBridgeExtremePairLimitLaw : Measure (ℝ × ℝ))
  let d (x : ℝ × ℝ) (_ : Bool) := x
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  change (μ.map d).map (fun g : Bool → ℝ × ℝ ↦ g v) = μ
  rw [Measure.map_map (measurable_pi_apply v) hd]
  exact Measure.map_id

theorem tendsto_measureReal_bandCountNormalizedRawSwitchBridgeExtremePair_rectangle
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw))
    (b : Bool) (u v : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      ((fun A ↦ bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n) A b) ⁻¹' (Iic u ×ˢ Iic v)))
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply b)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval] at h
  refine (tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto h u v).congr fun n ↦ ?_
  let R := bandJointCountNormalizedRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ × ℝ ↦ g b)).real (Iic u ×ˢ Iic v) =
    μ.real ((fun A ↦ R A b) ⁻¹' (Iic u ×ˢ Iic v))
  rw [Measure.map_map (measurable_pi_apply b) hR]
  exact congrArg ENNReal.toReal
    (Measure.map_apply ((measurable_pi_apply b).comp hR) (measurableSet_Iic.prod measurableSet_Iic))

end NHBandPoisson
