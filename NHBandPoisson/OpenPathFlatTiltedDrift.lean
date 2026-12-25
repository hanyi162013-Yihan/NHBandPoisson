module

public import NHBandPoisson.OpenPathFlatTiltShift

/-! The exact finite-length path drift from the tilted Gaussian. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathFlatScaledTiltDrift (q W : ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ))) (openPathFlatTiltShift q W n)

private theorem quadraticOpenInterpolatedPath_const (n : ℕ) (c u : ℝ) :
    quadraticOpenInterpolatedPath n c (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ u)) =
      (c * (((n + 1 : ℕ) : ℝ) * u)) • unitIntervalTime := by
  have hS : quadraticOpenEndpointSum n (WithLp.toLp 2 (fun _ ↦ u)) = ((n + 1 : ℕ) : ℝ) * u := by
    rw [quadraticOpenEndpointSum_apply]
    change (∑ _ : Fin (n + 1), u) = _
    simp [nsmul_eq_mul]
  rw [quadraticOpenInterpolatedPath_eq_centered_add_endpoint, quadraticRingInterpolatedPath_const, hS]
  simp [openBulkPathFromEndpoint]

theorem norm_openPathFlatScaledTiltDrift_sub_bulk_le {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    ‖openPathFlatScaledTiltDrift q W n - quadraticOpenBulkScaledDrift q W n • unitIntervalTime‖ ≤
      openPathFlatDriftResponseBound q / (2 * Real.sqrt (W * ((n + 1 : ℕ) : ℝ))) := by
  let M : ℝ := (n + 1 : ℕ)
  let a := 2 * (1 - q) / 3
  let c := Real.sqrt (W / M)
  let b := 1 / (2 * W)
  let u := b * a⁻¹
  let X : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ u)
  let T := quadraticOpenInterpolatedPath n c
  let Y := openPathFlatTiltShift q W n
  let B := openPathFlatDriftResponseBound q
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hM : 0 < M := by unfold M; positivity
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by unfold b; positivity
  have hD : T X = quadraticOpenBulkScaledDrift q W n • unitIntervalTime := by
    have h := quadraticOpenInterpolatedPath_const n c u
    change T X = (c * (M * u)) • unitIntervalTime at h
    rw [h]
    congr 1
    unfold quadraticOpenBulkScaledDrift
    rw [coe_quadraticOpenEndpointVariance hq' hW, show n + 2 - 1 = n + 1 by omega]
    change c * (M * (b * a⁻¹)) = c * (3 * M / (2 * W * (1 - q))) / 2
    unfold b a
    field_simp [hW.ne', (sub_pos.mpr hq').ne']
  have hDiff : ‖T Y - quadraticOpenBulkScaledDrift q W n • unitIntervalTime‖ = ‖T (Y - X)‖ := by
    rw [← hD, map_sub]
  have hL : (∑ i, |(Y - X) i|) ≤ b * B := by
    have he (i : Fin (n + 1)) : (Y - X) i =
        b * ((((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i) - a⁻¹) := by
      change openPathFlatTiltShift q W n i - u = _
      rw [openPathFlatTiltShift_apply]
      unfold u b
      ring
    simp_rw [he, abs_mul, abs_of_nonneg hb, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' n) hb
  have hFactor : c * b = 1 / (2 * Real.sqrt (W * M)) := by
    unfold c b
    rw [Real.sqrt_div hW.le, Real.sqrt_mul hW.le]
    have hs := Real.sqrt_pos.mpr hW
    have ht := Real.sqrt_pos.mpr hM
    field_simp [hW.ne', hs.ne', ht.ne']
    nlinarith only [Real.sq_sqrt hW.le]
  change ‖T Y - quadraticOpenBulkScaledDrift q W n • unitIntervalTime‖ ≤ _
  rw [hDiff]
  calc
    _ ≤ c * (∑ i, |(Y - X) i|) := norm_quadraticOpenInterpolatedPath_le_sum_abs hc _
    _ ≤ c * (b * B) := mul_le_mul_of_nonneg_left hL hc
    _ = _ := by rw [← mul_assoc, hFactor, one_div, div_eq_mul_inv, mul_comm]

def addOpenPathDrift (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  p.1 + p.2

private theorem continuous_addOpenPathDrift : Continuous addOpenPathDrift :=
  continuous_fst.add continuous_snd

/-- The full cumulative path under the terminal tilt. -/
def openPathFlatQuadraticTiltedPathLaw (q W : ℝ) (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  ((openPathFlatQuadraticPathLaw q W n).prod (diracProba (openPathFlatScaledTiltDrift q W n))).map addOpenPathDrift

private theorem map_prod_dirac_addOpenPathDrift (P : ProbabilityMeasure C(unitInterval, ℝ))
    (d : C(unitInterval, ℝ)) :
    (P.prod (diracProba d)).map addOpenPathDrift = P.map (fun f ↦ f + d) := by
  let e (f : C(unitInterval, ℝ)) := (f, d)
  have he : Measurable e := measurable_id.prodMk measurable_const
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure C(unitInterval, ℝ)).prod (Measure.dirac d)).map addOpenPathDrift = _
  rw [Measure.prod_dirac, Measure.map_map continuous_addOpenPathDrift.measurable he]
  rfl

theorem openPathFlatQuadraticTiltedPathLaw_eq_map_add (q W : ℝ) (n : ℕ) :
    openPathFlatQuadraticTiltedPathLaw q W n =
      (openPathFlatQuadraticPathLaw q W n).map (fun f ↦ f + openPathFlatScaledTiltDrift q W n) :=
  map_prod_dirac_addOpenPathDrift _ _

theorem openPathFlatQuadraticTiltedPathLaw_eq_readout {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    (openPathFlatQuadraticTiltedPathLaw q W n : Measure C(unitInterval, ℝ)) =
      (openPathFlatQuadraticTiltedLaw q W n).map
        (quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))) := by
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))
  let μ := openPathFlatQuadraticIncrementLaw q W n
  let d := openPathFlatScaledTiltDrift q W n
  let g (x : EuclideanSpace ℝ (Fin (n + 1))) := x + openPathFlatTiltShift q W n
  let h (f : C(unitInterval, ℝ)) := f + d
  have hg : Measurable g := (continuous_id.add continuous_const).measurable
  have hh : Measurable h := (continuous_id.add continuous_const).measurable
  rw [openPathFlatQuadraticTiltedPathLaw_eq_map_add, ProbabilityMeasure.toMeasure_map,
    openPathFlatQuadraticTiltedLaw_eq_map_add hq hq' hW n]
  change (μ.map T).map h = (μ.map g).map T
  rw [Measure.map_map hh T.continuous.measurable, Measure.map_map T.continuous.measurable hg]
  congr 1
  funext x
  change T x + d = T (x + openPathFlatTiltShift q W n)
  rw [map_add]
  rfl

theorem openPathFlatQuadraticTiltedLaw_map_driftRemovedPath_eq {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (n : ℕ) :
    (openPathFlatQuadraticTiltedLaw q W n).map (fun x ↦
      quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ))) x -
        openPathFlatScaledTiltDrift q W n) =
      (openPathFlatQuadraticPathLaw q W n : Measure C(unitInterval, ℝ)) := by
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))
  let μ := openPathFlatQuadraticIncrementLaw q W n
  let g (x : EuclideanSpace ℝ (Fin (n + 1))) := x + openPathFlatTiltShift q W n
  let h (x : EuclideanSpace ℝ (Fin (n + 1))) := T x - openPathFlatScaledTiltDrift q W n
  have hg : Measurable g := (continuous_id.add continuous_const).measurable
  have hh : Measurable h := (T.continuous.sub continuous_const).measurable
  rw [openPathFlatQuadraticTiltedLaw_eq_map_add hq hq' hW n]
  change (μ.map g).map h = μ.map T
  rw [Measure.map_map hh hg]
  congr 1
  funext x
  change T (x + openPathFlatTiltShift q W n) - T (openPathFlatTiltShift q W n) = T x
  rw [map_add, add_sub_cancel_right]

open PlanarPoissonSample

theorem tendsto_openPathFlatScaledTiltDrift_of_ratio {q α : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 α)) :
    Tendsto (fun n ↦ openPathFlatScaledTiltDrift q (W n) (k n)) atTop
      (𝓝 (((3 / (4 * (1 - q))) * Real.sqrt α) • unitIntervalTime)) := by
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let B := openPathFlatDriftResponseBound q
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hM₁ (n : ℕ) : 1 ≤ M n := by
    unfold M
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n))
  have hα : 0 ≤ α := le_of_tendsto_of_tendsto' tendsto_const_nhds hRatio
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (hW n).le)
  have hα' : 0 < α + 1 := by linarith only [hα]
  have hWlim : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hM.const_mul_atTop (inv_pos.mpr hα'))
    filter_upwards [hRatio.eventually (Iio_mem_nhds (lt_add_one α))] with n hn
    have h := (div_lt_iff₀ (hW n)).mp hn
    change (α + 1)⁻¹ * M n ≤ W n
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hα').mpr (h.le.trans_eq (mul_comm _ _))
  have hWM : Tendsto (fun n ↦ W n * M n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_right (hW n).le (hM₁ n)) hWlim
  have hRate : Tendsto (fun n ↦ B / (2 * Real.sqrt (W n * M n))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWM)).const_mul (B / 2)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change B / 2 * (Real.sqrt (W n * M n))⁻¹ = B / (2 * Real.sqrt (W n * M n))
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  have hBulk : Tendsto (fun n ↦ quadraticOpenBulkScaledDrift q (W n) (k n)) atTop
      (𝓝 ((3 / (4 * (1 - q))) * Real.sqrt α)) := by
    simp only [quadraticOpenBulkScaledDrift_eq hq' (hW _)]
    exact ((Real.continuous_sqrt.tendsto α).comp hRatio).const_mul _
  have hBase : Tendsto (fun n ↦ quadraticOpenBulkScaledDrift q (W n) (k n) • unitIntervalTime) atTop
      (𝓝 (((3 / (4 * (1 - q))) * Real.sqrt α) • unitIntervalTime)) :=
    ((continuous_id.smul continuous_const).tendsto _).comp hBulk
  apply hBase.congr_dist
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hRate
  rw [dist_comm, dist_eq_norm]
  exact norm_openPathFlatScaledTiltDrift_sub_bulk_le hq hq' (hW n) (k n)

/-- The exact terminally tilted path retains the same linear drift as
the bulk approximation when the length to width ratio converges. -/
theorem tendsto_openPathFlatQuadraticTiltedPathLaw_of_ratio {q α : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 α)) :
    Tendsto (fun n ↦ openPathFlatQuadraticTiltedPathLaw q (W n) (k n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f +
        ((3 / (4 * (1 - q))) * Real.sqrt α) • unitIntervalTime))) := by
  let D : C(unitInterval, ℝ) := ((3 / (4 * (1 - q))) * Real.sqrt α) • unitIntervalTime
  have hD : Tendsto (fun n ↦ diracProba (openPathFlatScaledTiltDrift q (W n) (k n))) atTop
      (𝓝 (diracProba D)) := continuous_diracProba.continuousAt.tendsto.comp
        (tendsto_openPathFlatScaledTiltDrift_of_ratio hq hq' k hk W hW hRatio)
  have hP := tendsto_openPathFlatQuadraticPathLaw_scaledBrownian hq hq' k hk W hW
  have h := (ProbabilityMeasure.continuous_map continuous_addOpenPathDrift).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hD))
  change Tendsto (fun n ↦ openPathFlatQuadraticTiltedPathLaw q (W n) (k n)) atTop (𝓝 _) at h
  rw [map_prod_dirac_addOpenPathDrift] at h
  have hEq : (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f)).map
      (fun f ↦ f + D) = poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f + D) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map
      (fun f ↦ quadraticRingBridgeScale q • f)).map (fun f ↦ f + D) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hEq] at h
  exact h

end NHBandPoisson
