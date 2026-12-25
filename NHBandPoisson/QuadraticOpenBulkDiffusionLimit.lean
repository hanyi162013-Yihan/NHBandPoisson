module

public import NHBandPoisson.QuadraticOpenBulkTiltedPath
public import NHBandPoisson.UnitIntervalBridge

/-! After removing the deterministic drift, the scaled open cumulative path
is a centered bridge plus an independent Gaussian endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace NHBandPoisson

def openBulkPathFromEndpoint (p : C(unitInterval, ℝ) × ℝ) : C(unitInterval, ℝ) :=
  p.1 + p.2 • unitIntervalTime

theorem continuous_openBulkPathFromEndpoint : Continuous openBulkPathFromEndpoint :=
  continuous_fst.add (continuous_snd.smul continuous_const)

def quadraticOpenBulkDiffusionEndpointLaw (q : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (3 / (2 * (1 - q)) : ℝ).toNNReal, inferInstance⟩

theorem quadraticOpenEndpointDriftLaw_map_center_scale {q W : ℝ} (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    let d := quadraticOpenEndpointVariance q W (n + 2)
    let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
    (quadraticOpenEndpointDriftLaw q W (n + 2)).map (fun x ↦ c * (x - (d : ℝ) / 2)) =
      (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ) := by
  intro d c
  let a (s : ℝ) := s - (d : ℝ) / 2
  let b (s : ℝ) := c * s
  have ha : Measurable a := measurable_id.sub_const _
  have hb : Measurable b := measurable_id.const_mul _
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hVar : v * d = (3 / (2 * (1 - q)) : ℝ).toNNReal := by
    apply NNReal.coe_injective
    have hQ : 0 < 1 - q := sub_pos.mpr hq'
    have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hc : c ^ 2 = W / ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (div_nonneg hW.le hm.le)
    have hd : (d : ℝ) = 3 * ((n + 1 : ℕ) : ℝ) / (2 * W * (1 - q)) := by
      rw [coe_quadraticOpenEndpointVariance hq' hW, show n + 2 - 1 = n + 1 by omega]
    rw [NNReal.coe_mul]
    change c ^ 2 * (d : ℝ) = _
    rw [hc, hd, Real.coe_toNNReal _ (by positivity)]
    field_simp [hm.ne', hW.ne', hQ.ne']
  change (quadraticOpenEndpointDriftLaw q W (n + 2)).map (b ∘ a) =
    (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ)
  rw [← Measure.map_map hb ha, quadraticOpenEndpointDriftLaw_eq_gaussian]
  change ((gaussianReal ((d : ℝ) / 2) d).map (fun s ↦ s - (d : ℝ) / 2)).map (c * ·) = _
  rw [gaussianReal_map_sub_const, sub_self, gaussianReal_map_const_mul, mul_zero]
  change gaussianReal 0 (v * d) = _
  rw [hVar]
  rfl

/-- Scaled cumulative path after subtracting the deterministic mean profile. -/
def quadraticOpenBulkDriftRemovedPathReadout (q W : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : C(unitInterval, ℝ) :=
  let d := quadraticOpenEndpointVariance q W (n + 2)
  let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
  openBulkPathFromEndpoint
    (quadraticRingInterpolatedPath (n + 1) c x, c * (quadraticOpenEndpointSum n x - (d : ℝ) / 2))

theorem quadraticOpenBulkDriftRemovedPathReadout_apply (q W : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (t : unitInterval) :
    quadraticOpenBulkDriftRemovedPathReadout q W n x t =
      Real.sqrt (W / ((n + 1 : ℕ) : ℝ)) *
        ((∑ i, x i * quadraticRingPrefixWeight (n + 1) (t : ℝ) i) -
          (quadraticOpenEndpointVariance q W (n + 2) : ℝ) / 2 * (t : ℝ)) := by
  unfold quadraticOpenBulkDriftRemovedPathReadout openBulkPathFromEndpoint unitIntervalTime
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    smul_eq_mul, quadraticRingInterpolatedPath_apply, quadraticRingCenteredPrefixWeight, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, quadraticOpenEndpointSum_apply]
  ring

def quadraticOpenBulkDriftRemovedPathLaw (q W : ℝ) (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  ((quadraticOpenBulkCenteredPathLaw q W n).prod (quadraticOpenBulkDiffusionEndpointLaw q)).map
    openBulkPathFromEndpoint

theorem quadraticOpenBulkDriftRemovedPathLaw_eq_map {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    (quadraticOpenBulkDriftRemovedPathLaw q W n : Measure C(unitInterval, ℝ)) =
      (quadraticOpenBulkTiltedIncrementLaw q W n).map (quadraticOpenBulkDriftRemovedPathReadout q W n) := by
  let d := quadraticOpenEndpointVariance q W (n + 2)
  let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
  let P : Measure C(unitInterval, ℝ) := quadraticOpenBulkCenteredPathLaw q W n
  let N := quadraticOpenEndpointDriftLaw q W (n + 2)
  let μ := quadraticOpenBulkTiltedIncrementLaw q W n
  let E (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    (quadraticRingInterpolatedPath (n + 1) c x, quadraticOpenEndpointSum n x)
  let f (s : ℝ) := c * (s - (d : ℝ) / 2)
  have hN : IsProbabilityMeasure N := by unfold N; rw [quadraticOpenEndpointDriftLaw_eq_gaussian]; infer_instance
  let : IsProbabilityMeasure N := hN
  have hf : Measurable f := (measurable_id.sub_const _).const_mul _
  have hE : Measurable E := (quadraticRingInterpolatedPath (n + 1) c).continuous.measurable.prodMk
    (quadraticOpenEndpointSum n).continuous.measurable
  have hF : Measurable (Prod.map id f : C(unitInterval, ℝ) × ℝ → C(unitInterval, ℝ) × ℝ) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  have hProd := Measure.map_prod_map P N measurable_id hf
  rw [Measure.map_id] at hProd
  have hPair : μ.map E = P.prod N := quadraticOpenBulkTilted_map_centered_endpoint hq hq' hW n
  have hScale : N.map f = (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ) :=
    quadraticOpenEndpointDriftLaw_map_center_scale hq' hW n
  change (P.prod (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ)).map openBulkPathFromEndpoint =
    μ.map (openBulkPathFromEndpoint ∘ Prod.map id f ∘ E)
  rw [← hScale, hProd, ← hPair, Measure.map_map hF hE,
    Measure.map_map continuous_openBulkPathFromEndpoint.measurable (hF.comp hE)]

def quadraticOpenBulkBrownianPathLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ((quadraticRingBrownianBridgePathLaw q hq hq').prod (quadraticOpenBulkDiffusionEndpointLaw q)).map
    openBulkPathFromEndpoint

/-- For every width schedule, the drift-removed coupled quadratic open path
converges to the Brownian path obtained by adding its independent endpoint
to the limiting bridge. -/
theorem tendsto_quadraticOpenBulkDriftRemovedPathLaw {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ quadraticOpenBulkDriftRemovedPathLaw q (W n) (k n)) atTop
      (𝓝 (quadraticOpenBulkBrownianPathLaw q hq hq')) := by
  have h := tendsto_quadraticOpenBulkCenteredPathLaw_bridge hq hq' k hk W hW
  exact (ProbabilityMeasure.continuous_map continuous_openBulkPathFromEndpoint).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds))

end NHBandPoisson
