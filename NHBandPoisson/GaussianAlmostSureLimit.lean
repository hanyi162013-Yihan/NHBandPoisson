module

public import NHBandPoisson.AlmostSureObservationLawComparison
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A pointwise limit of centered Gaussian observations remains
Gaussian when their variances have a finite limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def centeredGaussianRealLaw (v : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v.toNNReal,inferInstance⟩

theorem continuous_centeredGaussianRealLaw_atTop {V : ℕ → ℝ} {v : ℝ}
    (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n ↦ centeredGaussianRealLaw (V n)) atTop (𝓝 (centeredGaussianRealLaw v)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  change Tendsto (fun n ↦ charFun (gaussianReal 0 (V n).toNNReal) t) atTop
    (𝓝 (charFun (gaussianReal 0 v.toNNReal) t))
  simp only [charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  have hC : Continuous (fun w : ℝ ↦ Complex.exp (-(((w.toNNReal:ℝ):ℂ)*(t:ℂ)^2/2))) := by
    have hR : Continuous (fun w : ℝ ↦ (w.toNNReal:ℝ)) := NNReal.continuous_coe.comp continuous_real_toNNReal
    have hZ := Complex.continuous_ofReal.comp hR
    exact Complex.continuous_exp.comp ((hZ.mul_const _).div_const _).neg
  exact (hC.tendsto v).comp hV

theorem hasGaussianLaw_of_ae_tendsto_of_variance_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hG : ∀ n, HasGaussianLaw (X n) μ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hM : ∀ n, (∫ p, X n p ∂μ) = 0) (hA : ∀ᵐ p ∂μ, Tendsto (fun n ↦ X n p) atTop (𝓝 (Y p)))
    {v : ℝ} (hV : Tendsto (fun n ↦ variance (X n) μ) atTop (𝓝 v)) :
    HasGaussianLaw Y μ := by
  have h₁ : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (observationLaw μ hY)) := by
    apply tendsto_observationLaw_of_ae_eventually_dist_lt μ (F:=fun _ ↦ Y)
      (fun _ ↦ hY) hX _ tendsto_const_nhds
    filter_upwards [hA] with p hp
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hp ε hε] with n hn
    simpa only [dist_comm] using hn
  have hEq (n : ℕ) : centeredGaussianRealLaw (variance (X n) μ) = observationLaw μ (hX n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change gaussianReal 0 (variance (X n) μ).toNNReal = μ.map (X n)
    rw [(hG n).map_eq_gaussianReal,hM]
  have h₂ := (continuous_centeredGaussianRealLaw_atTop hV).congr (fun n ↦ hEq n)
  have hMap : μ.map Y = gaussianReal 0 v.toNNReal :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ h₂)
  exact ⟨hY.aemeasurable,hMap ▸ inferInstance⟩

end NHBandPoisson
