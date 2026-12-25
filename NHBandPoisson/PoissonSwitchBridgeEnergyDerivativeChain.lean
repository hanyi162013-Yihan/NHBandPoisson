module

public import NHBandPoisson.GaussianPairDensityDerivativeStep
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumDensity
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderVariance

/-! Four squared sine coordinates give a Lipschitz density. Each
additional pair supplies one more Lipschitz derivative. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3400000 in
def poissonSwitchBridgeEnergyPartialSumDerivativeChain (m : ℕ) :
    RealDensityDerivativeChain
      ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (poissonSwitchBridgeEnergyPartialSum (4+2*m))) m := by
  induction m with
  | zero =>
    let a := poissonSwitchVarianceRate/Real.pi^2
    have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
    let g := Classical.choose (exists_density_poissonSwitchBridgeEnergyPartialSum_with_translationBound
      (N:=4) (by decide))
    have hg := Classical.choose_spec (exists_density_poissonSwitchBridgeEnergyPartialSum_with_translationBound
      (N:=4) (by decide))
    let K := 1/a+17/(2*a^2)+2*(1/a)
    have hK : 0 ≤ K := by unfold K; positivity
    have h₁ : 1/a ≤ K := by
      unfold K
      linarith [show 0 ≤ 17/(2*a^2) by positivity,show 0 ≤ 2*(1/a) by positivity]
    have h₂ : 17/(2*a^2) ≤ K := by
      unfold K
      linarith [show 0 ≤ 1/a by positivity,show 0 ≤ 2*(1/a) by positivity]
    have h₃ : 2*(1/a) ≤ K := by
      unfold K
      linarith [show 0 ≤ 1/a by positivity,show 0 ≤ 17/(2*a^2) by positivity]
    refine ⟨fun _ ↦ g,fun _ ↦ K,fun _ _ ↦ ?_,fun t ↦ (hg.2.1 t).1,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim,hg.2.2.2.2⟩
    refine ⟨hK,fun t ↦ ?_,fun s t ↦ (hg.2.2.1 s t).trans
      (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)),hg.2.2.2.1.mono h₃⟩
    have h : g t ∈ Icc 0 (1/a) := hg.2.1 t
    rw [abs_of_nonneg h.1]
    exact h.2.trans h₁
  | succ m D =>
    let Ω := C(unitInterval, ℝ)
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
    let n := 4+2*m
    let Y := poissonSwitchBridgeEnergyPartialSum n
    let X (f : Ω) := poissonSwitchBridgeEnergyPartialSum (n+2) f-Y f
    let v (k : ℕ) := (poissonSwitchBridgeSineVariance k).toNNReal
    let B := poissonSwitchBridgeEnergyDensityBound
    have hY : Measurable Y := (continuous_poissonSwitchBridgeEnergyPartialSum n).measurable
    have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum (n+2)).measurable.sub hY
    have hInd : IndepFun X Y μ := (indepFun_poissonSwitchBridgeEnergyPartialSum_block n 2).symm
    have hv (k : ℕ) : v k ≠ 0 :=
      (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos k)).ne'
    have hMap : μ.map X = volume.withDensity (fun t ↦ ENNReal.ofReal
        (gaussianPairSquaredNormDensity (v n) (v (n+1)) t)) := by
      have he : X = fun f ↦ (unitIntervalSineCoordinate n f)^2+(unitIntervalSineCoordinate (n+1) f)^2 := by
        funext f
        change poissonSwitchBridgeEnergyPartialSum (n+2) f-poissonSwitchBridgeEnergyPartialSum n f = _
        simp only [poissonSwitchBridgeEnergyPartialSum,Finset.sum_range_add,add_sub_cancel_left]
        simp [Finset.sum_range_succ]
      rw [he]
      exact poissonSwitchBrownianBridgePathLaw_map_sineCoordinateSquarePair (by omega)
    have hConc (s e : ℝ) (he : 0 ≤ e) : μ.map Y (Ioc s (s+e)) ≤ ENNReal.ofReal (B*e) :=
      measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le (by unfold n; omega) s he
    have hFn : (fun f ↦ X f+Y f) = poissonSwitchBridgeEnergyPartialSum (4+2*(m+1)) := by
      have hn : 4+2*(m+1) = n+2 := by unfold n; omega
      rw [hn]
      funext f
      unfold X
      ring
    exact (D.add_gaussianPair hX hY hInd (hv n) (hv (n+1)) hMap
      poissonSwitchBridgeEnergyDensityBound_pos.le hConc).congr (congrArg (Measure.map · μ) hFn)

end NHBandPoisson.PlanarPoissonSample
