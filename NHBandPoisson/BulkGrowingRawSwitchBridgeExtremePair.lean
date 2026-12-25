module

public import NHBandPoisson.BulkGrowingRawSwitchReadout
public import NHBandPoisson.BulkGrowingRawSwitchBridgeMaximum
public import NHBandPoisson.PoissonRawSwitchBridgeExtremePair

/-! The ring and open-chain extrema share the same limiting pair.
Each view's rectangular probabilities converge to the bridge CDF. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawSwitchBridgeExtremePair {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ × ℝ :=
  unitDyadicExtremePair (bandJointRawSwitchBridgeProfile s z r A v)

theorem measurable_bandJointRawSwitchBridgeExtremePair {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawSwitchBridgeExtremePair (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitDyadicExtremePair fun m i ↦
    (measurable_bandJointRawCenteredSwitchProfile_eval s z r v (unitDyadicGrid m i)).sub
      ((measurable_bandJointRawCenteredSwitchProfile_eval s z r v 1).const_mul ((unitDyadicGrid m i:unitInterval):ℝ))

theorem bandJointRawSwitchBridgeExtremePair_eq_csSup {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawSwitchBridgeExtremePair s z r A v =
      (sSup (range fun t ↦ bandJointRawSwitchBridgeProfile s z r A v t),
       sSup (range fun t ↦ -bandJointRawSwitchBridgeProfile s z r A v t)) :=
  unitDyadicExtremePair_eq_csSup (by simp [bandJointRawSwitchBridgeProfile_eq,bandSegmentTieTimes])
    (exists_abs_unitIntervalBridgeProfile_bound (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin))
    (fun t ↦ tendsto_unitIntervalBridgeProfile_dyadicLower t
      (tendsto_bandJointRawCenteredSwitchProfile_dyadicLower s z r A v hFin t))

def bandJointRawSwitchBridgeExtremePairLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ × ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawSwitchBridgeExtremePair s z r)

def poissonDiagonalSwitchBridgeExtremePairLaw : ProbabilityMeasure (Bool → ℝ × ℝ) :=
  poissonSwitchBrownianBridgeExtremePairLaw.map (fun (x : ℝ × ℝ) (_ : Bool) ↦ x)

theorem dist_switchBridgeExtremePair_readout_le {η : ℝ} (hη : 0 ≤ η)
    {g : Bool → unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    (h : ∀ v t, |g v t-f t| ≤ η) :
    dist (fun _ : Bool ↦ unitIntervalExtremePair (unitIntervalBridge f))
      (fun v ↦ unitDyadicExtremePair (unitIntervalBridgeProfile (g v))) ≤ 2*η := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2*η)).mpr
  intro v
  rw [dist_comm]
  apply dist_unitDyadicExtremePair_le (by positivity) (unitIntervalBridge_one _)
  intro t
  rw [unitIntervalBridge_apply]
  exact abs_unitIntervalBridgeProfile_sub_le (h v) t

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_bandGrowingRawSwitchBridgeExtremePairLaw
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
      Tendsto (fun n ↦ bandJointRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBridgeExtremePairLaw) := by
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
  have hEq : poissonSwitchBrownianPathLaw.map T = poissonDiagonalSwitchBridgeExtremePairLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    change μ.map T = ((μ.map unitIntervalBridge).map unitIntervalExtremePair).map d
    rw [Measure.map_map continuous_unitIntervalExtremePair.measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map hd.measurable (continuous_unitIntervalExtremePair.comp continuous_unitIntervalBridge).measurable]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

theorem poissonDiagonalSwitchBridgeExtremePairLaw_eval (v : Bool) :
    poissonDiagonalSwitchBridgeExtremePairLaw.map (fun g ↦ g v) =
      poissonSwitchBrownianBridgeExtremePairLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let d (x : ℝ × ℝ) (_ : Bool) := x
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  change (μ.map d).map (fun g : Bool → ℝ × ℝ ↦ g v) = μ
  rw [Measure.map_map (measurable_pi_apply v) hd]
  exact Measure.map_id

theorem tendsto_measureReal_bandRawSwitchBridgeExtremePair_rectangle
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchBridgeExtremePairLaw))
    (b : Bool) (u v : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      ((fun A ↦ bandJointRawSwitchBridgeExtremePair (s n) (z n) (r n) A b) ⁻¹' (Iic u ×ˢ Iic v)))
      atTop (𝓝 (poissonSwitchBridgeExtremePairCDF u v)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply b)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalSwitchBridgeExtremePairLaw_eval] at h
  refine (tendsto_measureReal_bridgeExtremePair_rectangle_of_tendsto h u v).congr fun n ↦ ?_
  let R := bandJointRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointRawSwitchBridgeExtremePair _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ × ℝ ↦ g b)).real (Iic u ×ˢ Iic v) =
    μ.real ((fun A ↦ R A b) ⁻¹' (Iic u ×ˢ Iic v))
  rw [Measure.map_map (measurable_pi_apply b) hR]
  exact congrArg ENNReal.toReal
    (Measure.map_apply ((measurable_pi_apply b).comp hR) (measurableSet_Iic.prod measurableSet_Iic))

end NHBandPoisson
