module

public import NHBandPoisson.RingBlockMassBridgeCovariance
public import NHBandPoisson.QuadraticRingIncrementCubeTail

/-! The Gaussian centered bridge has the usual bridge increment
variance and a spatially constant marginal variance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

theorem integral_quadraticRingCenteredBridge_linear_zero {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (L : C(unitInterval, ℝ) →L[ℝ] ℝ) :
    (∫ f, L f ∂(quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))) = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let S := quadraticRingBridgeScale q • unitIntervalCenteredPath
  rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq']
  change (∫ f, L f ∂μ.map S) = 0
  rw [integral_map S.continuous.measurable.aemeasurable L.continuous.measurable.aestronglyMeasurable]
  exact integral_bridge_continuousLinearMap_zero (L.comp S)

theorem variance_quadraticRingCenteredBridge_eval_sub {q : ℝ} (hq : 0 ≤ q)
    (hq' : q < 1) (s t : unitInterval) :
    variance (fun f : C(unitInterval, ℝ) ↦ f s - f t)
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) =
      dist s t * (1 - dist s t) / (2 * (1 - q) / 3) := by
  let μ := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
  let X (u : unitInterval) (f : C(unitInterval, ℝ)) := f u
  let d := dist s t
  let D := 2 * (1 - q) / 3
  let : IsGaussian μ := isGaussian_quadraticRingCenteredBridgeLaw hq hq'
  have hLp (u : unitInterval) : MemLp (X u) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (ContinuousMap.evalCLM ℝ u)).memLp_two
  have hVar (u : unitInterval) : variance (X u) μ = (1 / 12) / D := by
    have h := covariance_quadraticRingCenteredBridge_at hq hq' u u
    change cov[X u, X u; μ] = _ at h
    rw [covariance_self (hLp u).aemeasurable] at h
    simpa only [D, sub_self, abs_zero, zero_mul, zero_div, sub_zero] using h
  have hCov : cov[X s, X t; μ] = (1 / 12 - d * (1 - d) / 2) / D := by
    have h := covariance_quadraticRingCenteredBridge_at hq hq' s t
    change cov[X s, X t; μ] = _ at h
    simpa only [D, d, Subtype.dist_eq, Real.dist_eq] using h
  change variance (X s - X t) μ = d * (1 - d) / D
  rw [variance_sub (hLp s) (hLp t), hVar, hVar, hCov]
  ring

theorem hasSubgaussianMGF_quadraticRingCenteredBridge_eval_sub {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (s t : unitInterval) :
    HasSubgaussianMGF (fun f : C(unitInterval, ℝ) ↦ f s - f t)
      (dist s t / (2 * (1 - q) / 3)).toNNReal
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) := by
  let μ := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
  let L : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s - ContinuousMap.evalCLM ℝ t
  let : IsGaussian μ := isGaussian_quadraticRingCenteredBridgeLaw hq hq'
  have hLaw : HasGaussianLaw (fun f ↦ L f) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hD : 0 < 2 * (1 - q) / 3 := by positivity
  change HasSubgaussianMGF (fun f ↦ L f) (dist s t / (2 * (1 - q) / 3)).toNNReal μ
  refine hasSubgaussianMGF_of_centered_hasGaussianLaw_le hLaw
    (integral_quadraticRingCenteredBridge_linear_zero hq hq' L) ?_
  change variance (fun f : C(unitInterval, ℝ) ↦ f s - f t) μ ≤ _
  rw [variance_quadraticRingCenteredBridge_eval_sub hq hq' s t,
    Real.coe_toNNReal _ (div_nonneg dist_nonneg hD.le)]
  exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (dist s t)]) hD.le

theorem hasSubgaussianMGF_quadraticRingCenteredBridge_eval {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (t : unitInterval) :
    HasSubgaussianMGF (fun f : C(unitInterval, ℝ) ↦ f t) (1 / (8 * (1 - q)) : ℝ).toNNReal
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) := by
  let μ := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
  let L : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  let : IsGaussian μ := isGaussian_quadraticRingCenteredBridgeLaw hq hq'
  have hLaw : HasGaussianLaw (fun f ↦ L f) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  change HasSubgaussianMGF (fun f ↦ L f) (1 / (8 * (1 - q)) : ℝ).toNNReal μ
  refine hasSubgaussianMGF_of_centered_hasGaussianLaw_le hLaw
    (integral_quadraticRingCenteredBridge_linear_zero hq hq' L) ?_
  have h := covariance_quadraticRingCenteredBridge_at hq hq' t t
  change cov[fun f ↦ L f, fun f ↦ L f; μ] = _ at h
  rw [covariance_self hLaw.aemeasurable, sub_self, abs_zero, zero_mul, zero_div, sub_zero] at h
  rw [Real.coe_toNNReal _ (by positivity), h]
  exact le_of_eq (by field_simp [(sub_pos.mpr hq').ne']; ring)

end NHBandPoisson

