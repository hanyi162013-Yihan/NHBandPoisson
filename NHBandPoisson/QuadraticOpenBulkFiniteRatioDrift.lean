module

public import NHBandPoisson.QuadraticOpenBulkBrownianScaling

/-! The coupled quadratic model gives Brownian motion with linear drift
when the block count and width are comparable. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

/-- The scaled expected endpoint under the terminal tilt. -/
def quadraticOpenBulkScaledDrift (q W : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (W / ((n + 1 : ℕ) : ℝ)) * (quadraticOpenEndpointVariance q W (n + 2) : ℝ) / 2

theorem quadraticOpenBulkScaledDrift_eq {q W : ℝ} (hq : q < 1) (hW : 0 < W) (n : ℕ) :
    quadraticOpenBulkScaledDrift q W n =
      (3 / (4 * (1 - q))) * Real.sqrt (((n + 1 : ℕ) : ℝ) / W) := by
  let m : ℝ := (n + 1 : ℕ)
  let r := Real.sqrt (m / W)
  have hm : 0 < m := by unfold m; positivity
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hr₀ : 0 < r := Real.sqrt_pos.mpr (div_pos hm hW)
  have hr₂ : r ^ 2 = m / W := Real.sq_sqrt (div_nonneg hm.le hW.le)
  have hc : Real.sqrt (W / m) = r⁻¹ := by unfold r; rw [← Real.sqrt_inv, inv_div]
  unfold quadraticOpenBulkScaledDrift
  rw [coe_quadraticOpenEndpointVariance hq hW, show n + 2 - 1 = n + 1 by omega]
  change Real.sqrt (W / m) * (3 * m / (2 * W * (1 - q))) / 2 = (3 / (4 * (1 - q))) * r
  have hfrac : 3 * m / (2 * W * (1 - q)) = (3 / (2 * (1 - q))) * (m / W) := by
    field_simp [hW.ne', hq'.ne']
  rw [hc, hfrac, ← hr₂]
  field_simp [hr₀.ne', hq'.ne']
  norm_num

theorem map_openBulkPathFromEndpoint_prod_dirac (P : ProbabilityMeasure C(unitInterval, ℝ)) (a : ℝ) :
    (P.prod (diracProba a)).map openBulkPathFromEndpoint = P.map (fun f ↦ f + a • unitIntervalTime) := by
  let e (f : C(unitInterval, ℝ)) := (f, a)
  have he : Measurable e := measurable_id.prodMk measurable_const
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure C(unitInterval, ℝ)).prod (Measure.dirac a)).map openBulkPathFromEndpoint = _
  rw [Measure.prod_dirac, Measure.map_map continuous_openBulkPathFromEndpoint.measurable he]
  rfl

/-- The scaled cumulative path with its deterministic mean retained. -/
def quadraticOpenBulkTiltedScaledPathLaw (q W : ℝ) (n : ℕ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ((quadraticOpenBulkDriftRemovedPathLaw q W n).prod (diracProba (quadraticOpenBulkScaledDrift q W n))).map
    openBulkPathFromEndpoint

theorem quadraticOpenBulkTiltedScaledPathLaw_eq_readout {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    (quadraticOpenBulkTiltedScaledPathLaw q W n : Measure C(unitInterval, ℝ)) =
      (quadraticOpenBulkTiltedIncrementLaw q W n).map (fun x ↦
        quadraticOpenBulkDriftRemovedPathReadout q W n x + quadraticOpenBulkScaledDrift q W n • unitIntervalTime) := by
  have hRead : Measurable (quadraticOpenBulkDriftRemovedPathReadout q W n) := by
    unfold quadraticOpenBulkDriftRemovedPathReadout
    apply continuous_openBulkPathFromEndpoint.measurable.comp
    exact (quadraticRingInterpolatedPath _ _).continuous.measurable.prodMk
      (((quadraticOpenEndpointSum n).continuous.sub continuous_const).const_mul _).measurable
  unfold quadraticOpenBulkTiltedScaledPathLaw
  rw [map_openBulkPathFromEndpoint_prod_dirac, ProbabilityMeasure.toMeasure_map,
    quadraticOpenBulkDriftRemovedPathLaw_eq_map hq hq' hW n, Measure.map_map (by fun_prop) hRead]
  rfl

theorem tendsto_quadraticOpenBulkTiltedScaledPathLaw_of_ratio {q α : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 α)) :
    Tendsto (fun n ↦ quadraticOpenBulkTiltedScaledPathLaw q (W n) (k n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f +
        ((3 / (4 * (1 - q))) * Real.sqrt α) • unitIntervalTime))) := by
  let D := (3 / (4 * (1 - q))) * Real.sqrt α
  have hD : Tendsto (fun n ↦ quadraticOpenBulkScaledDrift q (W n) (k n)) atTop (𝓝 D) := by
    simp only [quadraticOpenBulkScaledDrift_eq hq' (hW _)]
    exact ((Real.continuous_sqrt.tendsto α).comp hRatio).const_mul _
  have hP := tendsto_quadraticOpenBulkDriftRemovedPathLaw_scaledBrownian hq hq' k hk W hW
  have hQ : Tendsto (fun n ↦ diracProba (quadraticOpenBulkScaledDrift q (W n) (k n))) atTop
      (𝓝 (diracProba D)) := continuous_diracProba.continuousAt.tendsto.comp hD
  have h := (ProbabilityMeasure.continuous_map continuous_openBulkPathFromEndpoint).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hQ))
  change Tendsto (fun n ↦ quadraticOpenBulkTiltedScaledPathLaw q (W n) (k n)) atTop (𝓝 _) at h
  rw [map_openBulkPathFromEndpoint_prod_dirac] at h
  have hEq : (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f)).map
      (fun f ↦ f + D • unitIntervalTime) =
    poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f + D • unitIntervalTime) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map
        (fun f ↦ quadraticRingBridgeScale q • f)).map (fun f ↦ f + D • unitIntervalTime) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hEq] at h
  exact h

end NHBandPoisson
