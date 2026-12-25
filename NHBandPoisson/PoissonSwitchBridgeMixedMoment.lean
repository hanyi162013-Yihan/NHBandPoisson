module

public import NHBandPoisson.PoissonSwitchBridgeMidpoint
public import NHBandPoisson.GaussianMixedFourthMoment

/-! The covariance kernel determines the mixed fourth moments
of bridge evaluations at two arbitrary times. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 10000000 in
private theorem integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw_of_le
    (s t : unitInterval) (hst : s ≤ t) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ (f s)^2*(f t)^2) μ ∧
      (∫ f, (f s)^2*(f t)^2 ∂μ) = poissonSwitchVarianceRate^2*
        (((s:ℝ)-(s:ℝ)^2)*((t:ℝ)-(t:ℝ)^2)+2*(min (s:ℝ) (t:ℝ)-(s:ℝ)*(t:ℝ))^2) := by
  intro μ
  let T : Fin 4 → unitInterval := ![0,s,t,1]
  have hT : Monotone T := Fin.monotone_iff_le_succ.mpr (fun i : Fin 3 ↦ by
    fin_cases i
    · exact s.2.1
    · exact hst
    · exact t.2.2)
  let E := poissonInterpolatedSwitchPathEval T
  have hE : Measurable E := (continuous_poissonInterpolatedSwitchPathEval T).measurable
  obtain ⟨hG,hMean,_⟩ := poissonSwitchBrownianBridgePathLaw_gaussian_marginal T hT (by rfl) (by rfl)
  have hGE : HasGaussianLaw E μ := ⟨hE.aemeasurable,hG⟩
  let D : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (R:=ℝ) 1).prod (ContinuousLinearMap.proj (R:=ℝ) 2)
  let X (f : C(unitInterval, ℝ)) := f s
  let Y (f : C(unitInterval, ℝ)) := f t
  have hXY : HasGaussianLaw (fun f ↦ (X f,Y f)) μ := hGE.map_fun D
  have hM (i : Fin 4) : (∫ f, f (T i) ∂μ) = 0 := by
    have h := hMean i
    change (∫ g : Fin 4 → ℝ, g i ∂μ.map E) = 0 at h
    rw [integral_map hE.aemeasurable (measurable_pi_apply i).aestronglyMeasurable] at h
    exact h
  have hCov := covariance_poissonSwitchBrownianBridgeEval T hT (by rfl) (by rfl)
  have hC : covariance X Y μ = poissonSwitchVarianceRate*(min (s:ℝ) (t:ℝ)-(s:ℝ)*(t:ℝ)) :=
    hCov 1 2
  have hV₁ : variance X μ = poissonSwitchVarianceRate*((s:ℝ)-(s:ℝ)^2) := by
    have h : covariance X X μ = poissonSwitchVarianceRate*(min (s:ℝ) (s:ℝ)-(s:ℝ)*(s:ℝ)) := hCov 1 1
    rwa [covariance_self (ContinuousMap.measurable_eval s).aemeasurable,min_self,← pow_two] at h
  have hV₂ : variance Y μ = poissonSwitchVarianceRate*((t:ℝ)-(t:ℝ)^2) := by
    have h : covariance Y Y μ = poissonSwitchVarianceRate*(min (t:ℝ) (t:ℝ)-(t:ℝ)*(t:ℝ)) := hCov 2 2
    rwa [covariance_self (ContinuousMap.measurable_eval t).aemeasurable,min_self,← pow_two] at h
  obtain ⟨hI,hX⟩ := integrable_and_integral_sq_mul_sq_of_centered_gaussian_pair hXY (hM 1) (hM 2)
  exact ⟨hI,hX.trans (by rw [hV₁,hV₂,hC]; ring)⟩

theorem integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw
    (s t : unitInterval) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ (f s)^2*(f t)^2) μ ∧
      (∫ f, (f s)^2*(f t)^2 ∂μ) = poissonSwitchVarianceRate^2*
        (((s:ℝ)-(s:ℝ)^2)*((t:ℝ)-(t:ℝ)^2)+2*(min (s:ℝ) (t:ℝ)-(s:ℝ)*(t:ℝ))^2) := by
  rcases le_total s t with h | h
  · exact integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw_of_le s t h
  · intro μ
    obtain ⟨hI,hE⟩ := integrable_and_integral_sq_eval_mul_sq_eval_poissonSwitchBrownianBridgePathLaw_of_le t s h
    have he : (fun f : C(unitInterval, ℝ) ↦ (f s)^2*(f t)^2) =
        (fun f ↦ (f t)^2*(f s)^2) := funext fun _ ↦ mul_comm _ _
    rw [he]
    refine ⟨hI,hE.trans ?_⟩
    rw [min_comm (t:ℝ) (s:ℝ)]
    ring

end NHBandPoisson.PlanarPoissonSample
