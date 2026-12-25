module

public import NHBandPoisson.PoissonSwitchBridgeEnergyIndependentTail
public import NHBandPoisson.GaussianPairSquaredNormConcentration
public import NHBandPoisson.IndependentIntervalConcentration

/-! Two sine coordinates are enough to bound the concentration
of every bridge energy partial sum with at least two modes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyDensityBound : ℝ :=
  gaussianPairSquaredNormDensityBound (poissonSwitchBridgeSineVariance 0).toNNReal
    (poissonSwitchBridgeSineVariance 1).toNNReal

theorem poissonSwitchBridgeEnergyDensityBound_pos :
    0 < poissonSwitchBridgeEnergyDensityBound :=
  gaussianPairSquaredNormDensityBound_pos (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos 0))
    (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos 1))

theorem measure_poissonSwitchBridgeEnergyPartialSum_two_Ioc_le
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    μ.map (poissonSwitchBridgeEnergyPartialSum 2) (Ioc x (x+ε)) ≤
      ENNReal.ofReal (poissonSwitchBridgeEnergyDensityBound*ε) := by
  intro μ
  let L (i : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate i f
  let P (f : C(unitInterval, ℝ)) := (L 0 f,L 1 f)
  let F (p : ℝ × ℝ) := p.1^2+p.2^2
  let v (i : ℕ) := (poissonSwitchBridgeSineVariance i).toNNReal
  have hL (i : ℕ) : Measurable (L i) := (unitIntervalSineCoordinate i).continuous.measurable
  have hv (i : ℕ) : v i ≠ 0 :=
    (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos i)).ne'
  have hP : Measurable P := (hL 0).prodMk (hL 1)
  have hF : Measurable F := by fun_prop
  have hG (i : ℕ) : μ.map (L i) = gaussianReal 0 (v i) :=
    poissonSwitchBrownianBridgePathLaw_map_sineCoordinate i
  have hInd : IndepFun (L 0) (L 1) μ :=
    iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.indepFun (by decide : (0:ℕ) ≠ 1)
  have hMap : μ.map P = (gaussianReal 0 (v 0)).prod (gaussianReal 0 (v 1)) := by
    rw [hInd.map_prod_eq_prod_map_map (hL 0).aemeasurable (hL 1).aemeasurable,hG,hG]
  have he : poissonSwitchBridgeEnergyPartialSum 2 = F ∘ P := by
    funext f
    simp [poissonSwitchBridgeEnergyPartialSum,Finset.sum_range_succ,F,P,L]
  rw [he,← Measure.map_map hF hP,hMap,Measure.map_apply hF measurableSet_Ioc]
  exact gaussianReal_prod_squaredNorm_Ioc_le 0 0 (hv 0) (hv 1) x hε

theorem measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le {N : ℕ} (hN : 2 ≤ N)
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    μ.map (poissonSwitchBridgeEnergyPartialSum N) (Ioc x (x+ε)) ≤
      ENNReal.ofReal (poissonSwitchBridgeEnergyDensityBound*ε) := by
  intro μ
  let X := poissonSwitchBridgeEnergyPartialSum 2
  let Y (f : C(unitInterval, ℝ)) := poissonSwitchBridgeEnergyPartialSum N f-X f
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum 2).measurable
  have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.sub hX
  have hInd : IndepFun X Y μ := by
    have h := indepFun_poissonSwitchBridgeEnergyPartialSum_block 2 (N-2)
    rwa [Nat.add_sub_of_le hN] at h
  have he : poissonSwitchBridgeEnergyPartialSum N = fun f ↦ X f+Y f := by
    funext f
    dsimp [Y]
    ring
  rw [he]
  exact measure_map_add_Ioc_le_of_indepFun hX hY hInd
    (fun x _ h ↦ measure_poissonSwitchBridgeEnergyPartialSum_two_Ioc_le x h) x hε

end NHBandPoisson.PlanarPoissonSample
