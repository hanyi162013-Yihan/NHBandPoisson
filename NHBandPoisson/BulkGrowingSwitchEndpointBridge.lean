module

public import NHBandPoisson.BulkGrowingSwitchFunctionalGaussianLimit
public import NHBandPoisson.BulkGrowingRawSwitchBridgeMaximum
public import NHBandPoisson.PoissonSwitchBridgeEndpoint

/-! The full-window fluctuation and the endpoint-centered path
have independent limits, shared by the two matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointSwitchEndpointBridgePathLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ × C(unitInterval, ℝ)) :=
  (bandJointInterpolatedCenteredSwitchPathLaw (W:=W) (L:=L) s z r).map
    (fun f v ↦ unitIntervalEndpointBridge (f v))

def poissonDiagonalSwitchEndpointBridgeLaw : ProbabilityMeasure (Bool → ℝ × C(unitInterval, ℝ)) :=
  (poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw).map (fun x _ ↦ x)

theorem exists_tendsto_bandGrowingSwitchEndpointBridgePathLaw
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
      Tendsto (fun n ↦ bandJointSwitchEndpointBridgePathLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchEndpointBridgeLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,hLaw⟩ :=
    exists_tendsto_bandGrowingSwitchFunctionalGaussianLaw hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  let D (f : Bool → C(unitInterval, ℝ)) (v : Bool) := unitIntervalEndpointBridge (f v)
  have hD : Continuous D := continuous_pi fun v ↦
    continuous_unitIntervalEndpointBridge.comp (continuous_apply v)
  have hEq : poissonDiagonalSwitchBrownianPathLaw.map D = poissonDiagonalSwitchEndpointBridgeLaw := by
    unfold poissonDiagonalSwitchEndpointBridgeLaw
    rw [← poissonSwitchBrownianPathLaw_map_endpointBridge]
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
    let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
    let e (x : ℝ × C(unitInterval, ℝ)) (_ : Bool) := x
    have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
    have he : Continuous e := continuous_pi fun _ ↦ continuous_id
    change (μ.map d).map D = (μ.map unitIntervalEndpointBridge).map e
    rw [Measure.map_map hD.measurable hd.measurable,
      Measure.map_map he.measurable continuous_unitIntervalEndpointBridge.measurable]
    rfl
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  rw [← hEq]
  exact (ProbabilityMeasure.continuous_map hD).continuousAt.tendsto.comp hLaw

def bandJointRawSwitchEndpointBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ × ℝ :=
  (bandJointRawCenteredSwitchProfile s z r A v 1,bandJointRawSwitchBridgeMaximum s z r A v)

theorem measurable_bandJointRawSwitchEndpointBridgeMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawSwitchEndpointBridgeMaximum (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ (measurable_bandJointRawCenteredSwitchProfile_eval s z r v 1).prodMk
    ((measurable_pi_apply v).comp (measurable_bandJointRawSwitchBridgeMaximum s z r))

def bandJointRawSwitchEndpointBridgeMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ × ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawSwitchEndpointBridgeMaximum s z r)

def poissonDiagonalSwitchEndpointBridgeMaximumLaw : ProbabilityMeasure (Bool → ℝ × ℝ) :=
  (poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw).map
    (fun (x : ℝ × C(unitInterval, ℝ)) (_ : Bool) ↦ (x.1,‖x.2‖))

theorem exists_tendsto_bandGrowingRawSwitchEndpointBridgeMaximumLaw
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
      Tendsto (fun n ↦ bandJointRawSwitchEndpointBridgeMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchEndpointBridgeMaximumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) :=
    (g v 1,unitDyadicAbsSup (unitIntervalBridgeProfile (g v)))
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := (f 1,‖unitIntervalBridge f‖)
  have hT : Continuous T := continuous_pi fun _ ↦
    (continuous_eval_const (1:unitInterval)).prodMk (continuous_norm.comp continuous_unitIntervalBridge)
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawSwitchEndpointBridgeMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/4,by positivity,fun g f hg ↦ ?_⟩
    apply lt_of_le_of_lt ((dist_pi_le_iff (show 0 ≤ 2*(ε/4) by positivity)).mpr fun v ↦ ?_) (by linarith)
    rw [Prod.dist_eq,max_le_iff]
    constructor
    · rw [dist_comm,Real.dist_eq]
      exact (hg v 1).le.trans (by linarith)
    · rw [dist_comm,Real.dist_eq]
      apply abs_unitDyadicAbsSup_sub_norm_le (by positivity)
      intro t
      rw [unitIntervalBridge_apply]
      exact abs_unitIntervalBridgeProfile_sub_le (fun u ↦ (hg v u).le) t
  have hEq : poissonSwitchBrownianPathLaw.map T = poissonDiagonalSwitchEndpointBridgeMaximumLaw := by
    unfold poissonDiagonalSwitchEndpointBridgeMaximumLaw
    rw [← poissonSwitchBrownianPathLaw_map_endpointBridge]
    apply ProbabilityMeasure.toMeasure_injective
    let e (x : ℝ × C(unitInterval, ℝ)) (_ : Bool) := (x.1,‖x.2‖)
    have he : Continuous e := continuous_pi fun _ ↦ continuous_fst.prodMk (continuous_norm.comp continuous_snd)
    change (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map T =
      ((poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map unitIntervalEndpointBridge).map e
    rw [Measure.map_map he.measurable continuous_unitIntervalEndpointBridge.measurable]
    rfl
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
