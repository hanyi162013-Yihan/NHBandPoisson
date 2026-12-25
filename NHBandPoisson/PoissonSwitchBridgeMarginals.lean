module

public import NHBandPoisson.PoissonSwitchBrownianBridge
public import NHBandPoisson.PoissonSwitchBrownianMarginals

/-! The bridge marginals are centered Gaussian with covariance
sigma squared times the Brownian bridge covariance kernel. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 8000000 in
theorem poissonSwitchBrownianBridgePathLaw_gaussian_marginal {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1) :
    let ρ := (poissonSwitchBrownianBridgePathLaw.map (poissonInterpolatedSwitchPathEval t) :
      Measure (Fin (k+1) → ℝ))
    IsGaussian ρ ∧ (∀ i : Fin (k+1), (∫ f, f i ∂ρ) = 0) ∧
      ∀ i j : Fin (k+1),
        cov[fun f ↦ f i,fun f ↦ f j;ρ] =
          poissonSwitchVarianceRate*(min (t i:ℝ) (t j:ℝ)-(t i:ℝ)*(t j:ℝ)) := by
  intro ρ
  let q (i : Fin (k+1)) := (t i:ℝ)
  let μ := ((poissonSwitchBrownianPathLaw.map (poissonInterpolatedSwitchPathEval t)) :
    Measure (Fin (k+1) → ℝ))
  let X (i : Fin (k+1)) (p : Fin (k+1) → ℝ) := p i
  let D := unitIntervalBridgeEvalLinear t
  have hD : Measurable D := D.continuous.measurable
  have hRead (p : Fin (k+1) → ℝ) (i : Fin (k+1)) : D p i = X i p-q i*X (Fin.last k) p := rfl
  have hMap : ρ = μ.map D := by
    change ((poissonSwitchBrownianBridgePathLaw.map (poissonInterpolatedSwitchPathEval t)) :
      Measure (Fin (k+1) → ℝ)) = μ.map D
    rw [poissonSwitchBrownianBridgePathLaw_eval t hT h₀ h₁,← poissonSwitchBrownianPathLaw_eval t hT h₀]
    rfl
  obtain ⟨hGaussian,hMean,hCov⟩ := poissonSwitchBrownianPathLaw_gaussian_marginal t hT h₀
  have hGaussian' : IsGaussian μ := hGaussian
  have hXG (i : Fin (k+1)) : HasGaussianLaw (X i) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).eval i
  have hXL i := (hXG i).memLp_two
  rw [hMap]
  refine ⟨((IsGaussian.hasGaussianLaw_id (μ:=μ)).map D).isGaussian_map,?_,?_⟩
  · intro i
    rw [integral_map hD.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    simp only [hRead]
    rw [integral_sub ((hXG i).integrable) (((hXG (Fin.last k)).integrable).const_mul _),
      integral_const_mul,hMean,hMean,mul_zero,sub_zero]
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hD.aemeasurable]
    have he (i : Fin (k+1)) : (fun p ↦ D p i) = X i-(fun p ↦ q i*X (Fin.last k) p) :=
      funext (fun p ↦ hRead p i)
    rw [he i,he j,covariance_sub_sub (hXL i) ((hXL (Fin.last k)).const_mul _)
      (hXL j) ((hXL (Fin.last k)).const_mul _)]
    have hCov' (i j : Fin (k+1)) : cov[X i,X j;μ] = poissonSwitchVarianceRate*min (q i) (q j) := hCov i j
    simp only [covariance_const_mul_left,covariance_const_mul_right,hCov']
    have hQ : q (Fin.last k) = 1 := by unfold q; rw [h₁]; rfl
    have hle (i : Fin (k+1)) : q i ≤ 1 := (t i).2.2
    rw [hQ,min_eq_left (hle i),min_eq_right (hle j),min_self]
    ring

end NHBandPoisson.PlanarPoissonSample
