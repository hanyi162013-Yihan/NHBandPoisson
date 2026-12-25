module

public import NHBandPoisson.PoissonSwitchFunctionalGaussianLimit

/-! The Brownian switch path has centered jointly Gaussian
evaluations with covariance given by the minimum of the times. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBrownianPathLaw_gaussian_marginal {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) :
    let ρ := (poissonSwitchBrownianPathLaw.map (poissonInterpolatedSwitchPathEval t) :
      Measure (Fin (k+1) → ℝ))
    IsGaussian ρ ∧ (∀ i : Fin (k+1), (∫ f, f i ∂ρ) = 0) ∧
      ∀ i j : Fin (k+1),
        cov[fun f ↦ f i,fun f ↦ f j;ρ] =
          poissonSwitchVarianceRate*min (t i:ℝ) (t j:ℝ) := by
  intro ρ
  let q (i : Fin (k+1)) := (t i:ℝ)
  let S := poissonSwitchBrownianTimeSet q
  let u := poissonSwitchBrownianTimeIndex q
  let μ := BrownianReal.projectiveFamily S
  let E : (S → ℝ) →L[ℝ] (Fin (k+1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R:=ℝ) (u i)
  have hMap : ρ = μ.map E := by
    change ((poissonSwitchBrownianPathLaw.map (poissonInterpolatedSwitchPathEval t)) :
      Measure (Fin (k+1) → ℝ)) = μ.map E
    rw [poissonSwitchBrownianPathLaw_eval t hT h₀]
    rfl
  have hTime (i : Fin (k+1)) : ((u i).1:ℝ) = q i*poissonSwitchVarianceRate :=
    Real.coe_toNNReal _ (mul_nonneg (t i).2.1 poissonSwitchVarianceRate_nonneg)
  rw [hMap]
  refine ⟨((IsGaussian.hasGaussianLaw_id (μ:=μ)).map E).isGaussian_map,?_,?_⟩
  · intro i
    rw [integral_map E.continuous.measurable.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    have h := integral_map (μ:=μ) (measurable_pi_apply (u i)).aemeasurable
      (f:=id) measurable_id.aestronglyMeasurable
    rw [(BrownianReal.measurePreserving_eval_projectiveFamily (u i)).map_eq] at h
    change (∫ p : S → ℝ, p (u i) ∂μ) = 0
    simpa only [id_eq,integral_id_gaussianReal] using h.symm
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable E.continuous.measurable.aemeasurable]
    change cov[fun p : S → ℝ ↦ p (u i),fun p : S → ℝ ↦ p (u j);BrownianReal.projectiveFamily S] = _
    rw [BrownianReal.covariance_eval_projectiveFamily,NNReal.coe_min,hTime,hTime]
    rcases le_total (q i) (q j) with h | h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h poissonSwitchVarianceRate_nonneg),mul_comm]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h poissonSwitchVarianceRate_nonneg),mul_comm]

end NHBandPoisson.PlanarPoissonSample
