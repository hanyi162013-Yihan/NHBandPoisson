module

public import NHBandPoisson.QuadraticOpenBulkDiffusionLimit

/-! The full interpolated prefix path of the coupled open Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

def quadraticOpenInterpolatedPath (n : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] C(unitInterval, ℝ) :=
  quadraticRingInterpolatedPath (n + 1) c +
    (c • quadraticOpenEndpointSum n).smulRight unitIntervalTime

theorem quadraticOpenInterpolatedPath_eq_centered_add_endpoint (n : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    quadraticOpenInterpolatedPath n c x =
      openBulkPathFromEndpoint
        (quadraticRingInterpolatedPath (n + 1) c x, c * quadraticOpenEndpointSum n x) := by
  simp only [quadraticOpenInterpolatedPath, openBulkPathFromEndpoint,
    add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

theorem quadraticOpenInterpolatedPath_apply (n : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (t : unitInterval) :
    quadraticOpenInterpolatedPath n c x t =
      c * ∑ i, x i * quadraticRingPrefixWeight (n + 1) (t : ℝ) i := by
  rw [quadraticOpenInterpolatedPath_eq_centered_add_endpoint]
  simp only [openBulkPathFromEndpoint, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, unitIntervalTime, ContinuousMap.coe_mk, quadraticRingInterpolatedPath_apply,
    quadraticRingCenteredPrefixWeight, quadraticOpenEndpointSum_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem norm_quadraticOpenInterpolatedPath_le_sum_abs {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖quadraticOpenInterpolatedPath n c x‖ ≤ c * ∑ i, |x i| := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mpr
  intro t
  rw [quadraticOpenInterpolatedPath_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (quadraticRingPrefixWeight_nonneg (n + 1) (t : ℝ) i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (quadraticRingPrefixWeight_le_one (n + 1) (t : ℝ) i)

theorem quadraticOpenInterpolatedPath_map_const_mul (n : ℕ) (c a : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    quadraticOpenInterpolatedPath n c (a • x) = quadraticOpenInterpolatedPath n (c * a) x := by
  ext t
  simp only [quadraticOpenInterpolatedPath_apply]
  change c * (∑ i, (a * x i) * quadraticRingPrefixWeight (n + 1) (t : ℝ) i) = _
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem gaussianReal_openEndpoint_map_scale {q W : ℝ} (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
    (gaussianReal 0 (quadraticOpenEndpointVariance q W (n + 2))).map (fun s ↦ c * s) =
      (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ) := by
  intro c
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.coe_injective
  have hQ : 0 < 1 - q := sub_pos.mpr hq'
  have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : c ^ 2 = W / ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (div_nonneg hW.le hm.le)
  change c ^ 2 * (quadraticOpenEndpointVariance q W (n + 2) : ℝ) =
    ((3 / (2 * (1 - q)) : ℝ).toNNReal : ℝ)
  rw [hc, coe_quadraticOpenEndpointVariance hq' hW, show n + 2 - 1 = n + 1 by omega,
    Real.coe_toNNReal _ (by positivity)]
  field_simp [hm.ne', hW.ne', hQ.ne']

/-- Under the centered bulk increments the full path has the same law as the
centered path plus the independent, normalized endpoint. -/
theorem quadraticOpenBulkIncrementLaw_map_interpolatedPath {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    (quadraticOpenBulkIncrementLaw q W n).map
        (quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))) =
      (quadraticOpenBulkDriftRemovedPathLaw q W n : Measure C(unitInterval, ℝ)) := by
  let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
  let μ := quadraticOpenBulkIncrementLaw q W n
  let T := quadraticRingInterpolatedPath (n + 1) c
  let S := quadraticOpenEndpointSum n
  let P : Measure C(unitInterval, ℝ) := quadraticOpenBulkCenteredPathLaw q W n
  let N := gaussianReal 0 (quadraticOpenEndpointVariance q W (n + 2))
  let e (x : EuclideanSpace ℝ (Fin (n + 1))) := (T x, S x)
  let f (s : ℝ) := c * s
  have hf : Measurable f := measurable_id.const_mul _
  have he : Measurable e := T.continuous.measurable.prodMk S.continuous.measurable
  have hF : Measurable (Prod.map id f : C(unitInterval, ℝ) × ℝ → C(unitInterval, ℝ) × ℝ) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  let : IsProbabilityMeasure (quadraticOpenBulkIncrementLaw q W n) := by
    unfold quadraticOpenBulkIncrementLaw; infer_instance
  have hI := (indepFun_quadraticOpenBulkCenteredPath_endpoint hq hq' hW n c).map_prod_eq_prod_map_map
    T.continuous.measurable.aemeasurable S.continuous.measurable.aemeasurable
  change μ.map e = P.prod (μ.map S) at hI
  rw [show μ.map S = N from quadraticOpenBulkIncrementLaw_map_endpoint hq hq' hW n] at hI
  have hProd := Measure.map_prod_map P N measurable_id hf
  rw [Measure.map_id] at hProd
  have hScale : N.map f = (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ) :=
    gaussianReal_openEndpoint_map_scale hq' hW n
  change μ.map (quadraticOpenInterpolatedPath n c) =
    (P.prod (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ)).map openBulkPathFromEndpoint
  rw [← hScale, hProd, ← hI, Measure.map_map hF he,
    Measure.map_map continuous_openBulkPathFromEndpoint.measurable (hF.comp he)]
  congr 1

end NHBandPoisson
