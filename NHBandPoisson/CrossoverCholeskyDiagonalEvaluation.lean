module

public import NHBandPoisson.CrossoverCholeskyDiagonalDriver
public import NHBandPoisson.CrossoverBrownianDriverCovariance

/-! At each time the doubled Cholesky diagonal driver is Gaussian
with the underlying Brownian variance and the doubled drift. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem map_crossoverBrownianFreeDriver_eval {T : ℝ} (hT : 0≤T) (t : unitInterval) :
    ((crossoverBrownianFreeDriverLaw T:Measure P).map (fun f ↦ f t))=
      gaussianReal 0 (T*(t:ℝ)).toNNReal := by
  let μ : Measure P := crossoverBrownianFreeDriverLaw T
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ t
  let _ : IsGaussian μ := isGaussian_crossoverBrownianFreeDriverLaw T
  have hMean : (∫ x,e x ∂μ)=0 := integral_crossoverBrownianFreeDriver_eval hT t
  have hVar : variance (fun x ↦ e x) μ = T*(t:ℝ) := by
    rw [← covariance_self e.continuous.measurable.aemeasurable]
    change cov[fun f : P ↦ f t,fun f : P ↦ f t;μ]=_
    rw [covariance_crossoverBrownianFreeDriver_eval hT,min_self]
  change μ.map e=_
  rw [IsGaussian.map_eq_gaussianReal e,hMean,hVar]

theorem map_crossoverCholeskyDiagonalFreePathLaw_doubleEval {T : ℝ} (hT : 0≤T)
    (v : ℝ) (t : unitInterval) :
    ((crossoverCholeskyDiagonalFreePathLaw T v:Measure P).map (fun f ↦ 2*f t))=
      gaussianReal (2*T*v*(t:ℝ)) (T*(t:ℝ)).toNNReal := by
  let S (f : P) := (1/2:ℝ) • f+(T*v) • unitIntervalTime
  let e (f : P) := f t
  let K (x : ℝ) := x+(2*T*v*(t:ℝ))
  let Z (f : P) := (2:ℝ)*f t
  have hS : Measurable S := by unfold S; fun_prop
  have he : Measurable e := (continuous_eval_const t).measurable
  have hZ : Measurable Z := measurable_const.mul he
  have hK : Measurable K := measurable_id.add_const _
  have hEq : Z ∘ S=K ∘ e := by
    funext f
    change (2:ℝ)*((1/2:ℝ)*f t+(T*v)*(t:ℝ))=f t+(2*T*v*(t:ℝ))
    ring
  change ((((crossoverBrownianFreeDriverLaw T).map S):Measure P).map Z)=_
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hZ hS,hEq,← Measure.map_map hK he,
    map_crossoverBrownianFreeDriver_eval hT,gaussianReal_map_add_const,zero_add]

end NHBandPoisson
