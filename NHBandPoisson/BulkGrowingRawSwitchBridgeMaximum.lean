module

public import NHBandPoisson.BulkGrowingRawSwitchMaximum
public import NHBandPoisson.BulkGrowingRawSwitchReadout
public import NHBandPoisson.PoissonRawSwitchBridgeMaximum

/-! In both matrix views the raw discrepancy from the observed
endpoint line has the same Brownian bridge supremum limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawSwitchBridgeProfile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) : ℝ :=
  unitIntervalBridgeProfile (bandJointRawCenteredSwitchProfile s z r A v) t

theorem bandJointRawSwitchBridgeProfile_eq {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) :
    bandJointRawSwitchBridgeProfile s z r A v t =
      (((bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) (cutPairView A v)).ncard:ℝ)-
        (t:ℝ)*((bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).ncard:ℝ))/Real.sqrt (r:ℝ) := by
  simp only [bandJointRawSwitchBridgeProfile,unitIntervalBridgeProfile,bandJointRawCenteredSwitchProfile,
    show ((1:unitInterval):ℝ) = 1 from rfl,one_mul]
  ring

def bandJointRawSwitchBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  unitDyadicAbsSup (bandJointRawSwitchBridgeProfile s z r A v)

theorem measurable_bandJointRawSwitchBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawSwitchBridgeMaximum (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitDyadicAbsSup fun m i ↦
    (measurable_bandJointRawCenteredSwitchProfile_eval s z r v (unitDyadicGrid m i)).sub
      ((measurable_bandJointRawCenteredSwitchProfile_eval s z r v 1).const_mul ((unitDyadicGrid m i:unitInterval):ℝ))

theorem bandJointRawSwitchBridgeMaximum_eq_csSup {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawSwitchBridgeMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ |bandJointRawSwitchBridgeProfile s z r A v t|) :=
  unitDyadicAbsSup_bridgeProfile_eq_csSup (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin)
    (tendsto_bandJointRawCenteredSwitchProfile_dyadicLower s z r A v hFin)

def bandJointRawSwitchBridgeMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawSwitchBridgeMaximum s z r)

def poissonDiagonalSwitchBrownianBridgeSupremumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchBrownianPathLaw.map (fun (f : C(unitInterval, ℝ)) (_ : Bool) ↦ ‖unitIntervalBridge f‖)

theorem dist_switchBridgeMaximum_readout_le {η : ℝ} (hη : 0 ≤ η)
    {g : Bool → unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    (h : ∀ v t, |g v t-f t| ≤ η) :
    dist (fun _ : Bool ↦ ‖unitIntervalBridge f‖)
      (fun v ↦ unitDyadicAbsSup (unitIntervalBridgeProfile (g v))) ≤ 2*η := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2*η)).mpr
  intro v
  rw [dist_comm,Real.dist_eq]
  apply abs_unitDyadicAbsSup_sub_norm_le (by positivity)
  intro t
  rw [unitIntervalBridge_apply]
  exact abs_unitIntervalBridgeProfile_sub_le (h v) t

theorem exists_tendsto_bandGrowingRawSwitchBridgeMaximumLaw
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
      Tendsto (fun n ↦ bandJointRawSwitchBridgeMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBrownianBridgeSupremumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicAbsSup (unitIntervalBridgeProfile (g v))
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := ‖unitIntervalBridge f‖
  have hT : Continuous T := continuous_pi fun _ ↦ continuous_norm.comp continuous_unitIntervalBridge
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchBridgeMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    exact lt_of_le_of_lt (dist_switchBridgeMaximum_readout_le (by positivity)
      (fun v t ↦ (hg v t).le)) (by linarith)
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
