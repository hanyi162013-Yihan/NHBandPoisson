module

public import NHBandPoisson.BulkGrowingRawSwitchBridgeMaximum
public import NHBandPoisson.PoissonRawSwitchBridgeUpperMaximum

/-! The largest upward discrepancy from the observed endpoint line
has the same Rayleigh limit in both matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawSwitchBridgeUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  unitDyadicUpperMaximum (bandJointRawSwitchBridgeProfile s z r A v)

theorem measurable_bandJointRawSwitchBridgeUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawSwitchBridgeUpperMaximum (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitDyadicUpperMaximum fun m i ↦
    (measurable_bandJointRawCenteredSwitchProfile_eval s z r v (unitDyadicGrid m i)).sub
      ((measurable_bandJointRawCenteredSwitchProfile_eval s z r v 1).const_mul ((unitDyadicGrid m i:unitInterval):ℝ))

theorem bandJointRawSwitchBridgeUpperMaximum_eq_csSup {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawSwitchBridgeUpperMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ bandJointRawSwitchBridgeProfile s z r A v t) := by
  apply unitDyadicUpperMaximum_eq_csSup
  · simp [bandJointRawSwitchBridgeProfile_eq,bandSegmentTieTimes]
  · exact exists_abs_unitIntervalBridgeProfile_bound
      (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin)
  · exact fun t ↦ tendsto_unitIntervalBridgeProfile_dyadicLower t
      (tendsto_bandJointRawCenteredSwitchProfile_dyadicLower s z r A v hFin t)

def bandJointRawSwitchBridgeUpperMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawSwitchBridgeUpperMaximum s z r)

def poissonDiagonalSwitchBridgeUpperMaximumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchBrownianBridgeUpperMaximumLaw.map (fun (x : ℝ) (_ : Bool) ↦ x)

theorem exists_tendsto_bandGrowingRawSwitchBridgeUpperMaximumLaw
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
      Tendsto (fun n ↦ bandJointRawSwitchBridgeUpperMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBridgeUpperMaximumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicUpperMaximum (unitIntervalBridgeProfile (g v))
  let d (x : ℝ) (_ : Bool) := x
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := unitIntervalSupremum (unitIntervalBridge f)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := hd.comp (continuous_unitIntervalSupremum.comp continuous_unitIntervalBridge)
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchBridgeUpperMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    apply lt_of_le_of_lt ((dist_pi_le_iff (show 0 ≤ 2*(ε/4) by positivity)).mpr fun v ↦ ?_) (by linarith)
    rw [dist_comm,Real.dist_eq]
    exact abs_unitDyadicUpperMaximum_bridgeProfile_sub_le (by positivity) (fun t ↦ (hg v t).le)
  have hEq : poissonSwitchBrownianPathLaw.map T = poissonDiagonalSwitchBridgeUpperMaximumLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
    change μ.map T = ((μ.map unitIntervalBridge).map unitIntervalSupremum).map d
    rw [Measure.map_map continuous_unitIntervalSupremum.measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map hd.measurable (continuous_unitIntervalSupremum.comp continuous_unitIntervalBridge).measurable]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
