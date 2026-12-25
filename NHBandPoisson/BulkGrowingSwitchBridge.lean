module

public import NHBandPoisson.BulkGrowingSwitchFunctionalGaussianLimit
public import NHBandPoisson.PoissonSwitchBrownianBridge

/-! Endpoint-centered interpolants of both matrix views converge
jointly to one Brownian bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def jointUnitIntervalBridge (f : Bool → C(unitInterval, ℝ)) (v : Bool) : C(unitInterval, ℝ) :=
  unitIntervalBridge (f v)

theorem continuous_jointUnitIntervalBridge : Continuous jointUnitIntervalBridge :=
  continuous_pi fun v ↦ continuous_unitIntervalBridge.comp (continuous_apply v)

def bandJointInterpolatedSwitchBridgePathLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  (bandJointInterpolatedCenteredSwitchPathLaw (W:=W) (L:=L) s z r).map jointUnitIntervalBridge

def poissonDiagonalSwitchBrownianBridgePathLaw : ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  poissonDiagonalSwitchBrownianPathLaw.map jointUnitIntervalBridge

theorem poissonDiagonalSwitchBrownianBridgePathLaw_eq :
    poissonDiagonalSwitchBrownianBridgePathLaw =
      poissonSwitchBrownianBridgePathLaw.map (fun f _ ↦ f) := by
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  change (μ.map d).map jointUnitIntervalBridge = (μ.map unitIntervalBridge).map d
  rw [Measure.map_map continuous_jointUnitIntervalBridge.measurable hd.measurable,
    Measure.map_map hd.measurable continuous_unitIntervalBridge.measurable]
  rfl

theorem exists_tendsto_bandGrowingSwitchBridgePathLaw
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
      Tendsto (fun n ↦ bandJointInterpolatedSwitchBridgePathLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBrownianBridgePathLaw) := by
  intro s
  obtain ⟨r,hR₀,hR,hShrink,hLaw⟩ :=
    exists_tendsto_bandGrowingSwitchFunctionalGaussianLaw hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  exact ⟨r,hR₀,hR,hShrink,(ProbabilityMeasure.continuous_map continuous_jointUnitIntervalBridge).continuousAt.tendsto.comp hLaw⟩

end NHBandPoisson
