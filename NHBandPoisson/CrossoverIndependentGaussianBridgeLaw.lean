module

public import NHBandPoisson.CrossoverScalarFrameLimit
public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.CyclicGaussianBridgeCoupling

/-! The interpolated Gaussian bridge made from independent
innovations has the standard Brownian bridge limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ProbabilityTheory Matrix

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

def crossoverGaussianBlockProbability (L : ℕ) : ProbabilityMeasure (Fin L → ℝ) :=
  ⟨crossoverGaussianBlockLaw L,inferInstance⟩

theorem tendsto_crossoverIidGaussianBridgePathLaw (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (ringIidGaussianPathSample (l n)))
      atTop (𝓝 (crossoverBrownianBridgePathLaw 1)) := by
  let L n := l n+1
  let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (1/2) 1 (L n)
  let B := quadraticRingBrownianBridgePathLaw (1/2) (by norm_num) (by norm_num)
  let S (f : P) := Real.sqrt (1/3) • f
  have hS : Continuous S := by unfold S; fun_prop
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hQ : Tendsto Q atTop (𝓝 B) :=
    tendsto_quadraticRingInterpolatedPathLaw_bridge (q:=1/2) (by norm_num) (by norm_num)
      L (fun n ↦ Nat.succ_pos _) hL (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hS
  have hB : B.map S=crossoverBrownianBridgePathLaw 1 := by
    have he := map_quadraticRingBrownianBridgePathLaw_crossoverTime (q:=1/2)
      (by norm_num) (by norm_num) (τ:=1/3) (by norm_num)
    rw [show (3*(1/3)/(2*(1-1/2)):ℝ)=1 by norm_num] at he
    exact he
  rw [hB] at h
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change ((Q n : Measure P).map S)=(crossoverGaussianBlockLaw (L n)).map (ringIidGaussianPathSample (l n))
  unfold Q L
  rw [quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample (κ := 1/3) (ρ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one,
    Measure.map_map hS.measurable (continuous_ringCyclicGaussianPathSample _ _ _).measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,S,ringCyclicGaussianPathSample,cyclicInnovationMatrix,
    zero_smul,sub_zero,inv_one,Matrix.one_mulVec,smul_smul]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/3)).ne',one_smul]

theorem tendsto_crossoverIidGaussianBridgeEvalLaw {I : Type*} [Fintype I] (t : I → unitInterval)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map
      (fun x j ↦ ringIidGaussianPathSample (l n) x (t j)))
      atTop (𝓝 ((crossoverBrownianBridgePathLaw 1).map (fun f j ↦ f (t j)))) := by
  let F (x : P) (i : I) := x (t i)
  have hF : Continuous F := continuous_pi fun i ↦ continuous_eval_const (t i)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_crossoverIidGaussianBridgePathLaw l hl) hF
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hF.measurable (continuous_ringIidGaussianPathSample (l n)).measurable

end NHBandPoisson
