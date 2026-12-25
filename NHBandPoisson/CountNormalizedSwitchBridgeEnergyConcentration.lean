module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTruncatedLaw
public import NHBandPoisson.PoissonSwitchBridgeEnergyAtomless
public import NHBandPoisson.GaussianQuadraticIntervalBound

/-! Conditioning on the independent midpoint gives a uniform
interval probability bound for the normalized bridge energy. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem exists_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Ioc_le :
    ∃ C > (0:ℝ), ∀ (x ε : ℝ), 0 ≤ ε →
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioc x (x+ε)) ≤
        C*Real.sqrt ε := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let U (f : C(unitInterval, ℝ)) := f unitIntervalBridgeMidpoint
  let R := unitIntervalBridgeMidpointResidual
  let v := (poissonSwitchVarianceRate/4).toNNReal
  let G := gaussianReal 0 v
  let Q := μ.map R
  let c : ℝ := (4/Real.pi)⁻¹
  let g := unitIntervalBridgeMidpointTent
  let A := c*unitIntervalPathEnergy g
  have hc : 0 < c := by unfold c; positivity
  have hA : 0 < A := mul_pos hc unitIntervalPathEnergy_midpointTent_pos
  have hv : 0 < v := Real.toNNReal_pos.mpr (div_pos poissonSwitchVarianceRate_pos (by norm_num))
  let M := 2*gaussianRealDensityUpperBound v/Real.sqrt A
  have hM : 0 < M := by
    unfold M gaussianRealDensityUpperBound
    positivity
  refine ⟨M,hM,fun x ε hε ↦ ?_⟩
  let K (p : ℝ × C(unitInterval, ℝ)) := c*unitIntervalPathEnergy (p.2+p.1 • g)
  let P (f : C(unitInterval, ℝ)) := (U f,R f)
  have hU : Measurable U := ContinuousMap.measurable_eval _
  have hR : Measurable R := continuous_unitIntervalBridgeMidpointResidual.measurable
  have hK : Continuous K := (continuous_unitIntervalPathEnergy.comp
    (continuous_snd.add (continuous_fst.smul continuous_const))).const_mul c
  have hP : Measurable P := hU.prodMk hR
  have hm : μ.map U = G := poissonSwitchBrownianBridgePathLaw_map_midpoint
  have hProd : μ.map P = G.prod Q := by
    rw [← hm]
    exact indepFun_poissonSwitchBrownianBridgeMidpoint_residual.map_prod_eq_prod_map_map
      hU.aemeasurable hR.aemeasurable
  have he : K ∘ P = fun f ↦ c*unitIntervalPathEnergy f :=
    funext fun f ↦ congrArg (fun p ↦ c*unitIntervalPathEnergy p) (unitIntervalBridgeMidpointResidual_add f)
  have hScaled :
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) =
        μ.map (fun f ↦ c*unitIntervalPathEnergy f) :=
    congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  rw [measureReal_def,hScaled,← he,← Measure.map_map hK.measurable hP,hProd,
    Measure.map_apply hK.measurable measurableSet_Ioc,Measure.prod_apply_symm (hK.measurable measurableSet_Ioc)]
  have hF (f : C(unitInterval, ℝ)) :
      G ((fun u ↦ (u,f)) ⁻¹' (K ⁻¹' Ioc x (x+ε))) ≤ ENNReal.ofReal (M*Real.sqrt ε) := by
    let B := 2*c*unitIntervalPathProductIntegral f g
    let D := c*unitIntervalPathEnergy f
    let b := -B/(2*A)
    let d := D-A*b^2
    have hPoly (u : ℝ) : K (u,f) = A*(u-b)^2+d := by
      change c*unitIntervalPathEnergy (f+u • g) = _
      rw [unitIntervalPathEnergy_add_smul]
      calc
        _ = A*u^2+B*u+D := by dsimp [A,B,D]; ring
        _ = _ := by dsimp [b,d]; field_simp [hA.ne']; ring
    change G ((fun u : ℝ ↦ K (u,f)) ⁻¹' Ioc x (x+ε)) ≤ _
    simp_rw [hPoly]
    have h := gaussianReal_quadratic_Ioc_le 0 hv.ne' hA b d x hε
    rw [Real.sqrt_div hε] at h
    rw [show 2*gaussianRealDensityUpperBound v*(Real.sqrt ε/Real.sqrt A) = M*Real.sqrt ε by
      dsimp [M]
      ring] at h
    exact h
  haveI : IsProbabilityMeasure Q :=
    ⟨by rw [show Q = μ.map R from rfl,Measure.map_apply hR MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hBound : (∫⁻ f, G ((fun u ↦ (u,f)) ⁻¹' (K ⁻¹' Ioc x (x+ε))) ∂Q) ≤
      ENNReal.ofReal (M*Real.sqrt ε) := by
    calc
      _ ≤ ∫⁻ _f, ENNReal.ofReal (M*Real.sqrt ε) ∂Q := lintegral_mono hF
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hM.le (Real.sqrt_nonneg _)))

end NHBandPoisson.PlanarPoissonSample
