module

public import NHBandPoisson.UnitExponentialMaximumConcentration

/-! The largest squared coordinate share of a complex spherical vector has
a Gumbel limit after multiplying by the width and subtracting its logarithm. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_observationLaw_of_dist_tendsto_zero {Ω : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F G : ∀ n, Ω n → X} (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hClose : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 Q) := by
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  let P n := observationLaw (μ n) (hF n)
  let R n := observationLaw (μ n) (hG n)
  have hDist : Tendsto (fun n ↦ dist (H (P n)) (H (R n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / 2
    have hd : 0 < d := half_pos hε
    filter_upwards [(hClose d hd).eventually (gt_mem_nhds hd)] with n hn
    have hSmall : μ n {x | d < dist (F n x) (G n x)} ≤ ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n) _)]
      exact ENNReal.ofReal_le_ofReal hn.le
    have hLe : dist (H (P n)) (H (R n)) ≤ d :=
      levyProkhorovDist_map_le_of_far_measure_le (μ n) (hF n) (hG n) hd.le hSmall
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hLe.trans_lt (half_lt_self hε)
  exact (H.symm.continuous.tendsto (H Q)).comp (((H.continuous.tendsto Q).comp hQ).congr_dist hDist)

def centeredSphericalMaximum (W : ℕ) (u : Fin W → ℝ) : ℝ :=
  (W : ℝ) * finiteRealMaximum W u - Real.log W

theorem measurable_centeredSphericalMaximum (W : ℕ) : Measurable (centeredSphericalMaximum W) :=
  (((continuous_finiteRealMaximum W).const_mul (W : ℝ)).sub continuous_const).measurable

def centeredSphericalMaximumLaw (W : ℕ) : ProbabilityMeasure ℝ :=
  observationLaw (sphericalCoordinateShareLaw W) (measurable_centeredSphericalMaximum W)

theorem scaled_finiteRealMaximum_of_normalize {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ)
    (hA : 0 < powerAverage 1 x) :
    (W : ℝ) * finiteRealMaximum W (normalizeCoordinateWeights x) =
      finiteRealMaximum W x / powerAverage 1 x := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hAvg : powerAverage 1 x = (∑ j : Fin W, x j) / W := by simp [powerAverage]
  have hSum : 0 < ∑ j : Fin W, x j := by
    rw [hAvg] at hA
    exact (div_pos_iff_of_pos_right hW').mp hA
  change (W : ℝ) * finiteRealMaximum W (fun i ↦ x i / ∑ j : Fin W, x j) = _
  rw [finiteRealMaximum_div_pos hW x hSum, hAvg]
  field_simp

theorem abs_centeredSphericalMaximum_normalize_sub_le
    {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (hA : |powerAverage 1 x - 1| ≤ d) (hM : finiteRealMaximum W x ≤ 2 * Real.log W) :
    |centeredSphericalMaximum W (normalizeCoordinateWeights x) - centeredExponentialMaximum W x| ≤
      4 * Real.log W * d := by
  let a := powerAverage 1 x
  let m := finiteRealMaximum W x
  have hHalf : 1 / 2 ≤ a := by
    have h := (abs_le.mp hA).1
    change -d ≤ a - 1 at h
    linarith
  have ha : 0 < a := by linarith
  have hm : 0 ≤ m := ha.le.trans (powerAverage_one_le_maximum hW x)
  have hEq : centeredSphericalMaximum W (normalizeCoordinateWeights x) - centeredExponentialMaximum W x =
      m * (1 - a) / a := by
    unfold centeredSphericalMaximum centeredExponentialMaximum
    rw [scaled_finiteRealMaximum_of_normalize hW x ha]
    change m / a - Real.log W - (m - Real.log W) = m * (1 - a) / a
    field_simp
    ring
  rw [hEq, abs_div, abs_mul, abs_of_nonneg hm, abs_of_nonneg ha.le, abs_sub_comm]
  have hProd : m * |a - 1| ≤ m * d := mul_le_mul_of_nonneg_left hA hm
  calc
    _ ≤ 2 * (m * d) := by
      apply (div_le_iff₀ ha).mpr
      have h := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2 * (m * d) by positivity)
      linarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hM hd
      linarith

private theorem tendsto_log_mul_inverseQuarter :
    Tendsto (fun W : ℕ ↦ Real.log W * (W : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  apply (h.comp tendsto_natCast_atTop_atTop).congr
  intro W
  change Real.log W / (W : ℝ) ^ (1 / 4 : ℝ) = _
  rw [Real.rpow_neg (Nat.cast_nonneg W), div_eq_mul_inv]

set_option maxHeartbeats 900000 in
theorem tendsto_real_sphericalMaximumNormalizationError (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real
      {x | ε < dist (centeredExponentialMaximum W x)
        (centeredSphericalMaximum W (normalizeCoordinateWeights x))}) atTop (𝓝 0) := by
  let d (W : ℕ) := (W : ℝ) ^ (-(1 / 4 : ℝ))
  have hD : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hErr : Tendsto (fun W : ℕ ↦ 4 * Real.log W * d W) atTop (𝓝 0) := by
    simpa [d, mul_assoc] using tendsto_log_mul_inverseQuarter.const_mul 4
  have hRate : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 / 2 : ℝ)) + (W : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have h₂ : Tendsto (fun W : ℕ ↦ (W : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
    simpa using h₁.add h₂
  have hBound : ∀ᶠ W in atTop, (unitExpSample W).real
      {x | ε < dist (centeredExponentialMaximum W x) (centeredSphericalMaximum W (normalizeCoordinateWeights x))} ≤
        (W : ℝ) ^ (-(1 / 2 : ℝ)) + (W : ℝ) ^ (-(1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hD.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hErr.eventually (gt_mem_nhds hε)] with W hW hSmall hE
    have hW' : (0 : ℝ) < W := by exact_mod_cast (show 0 < W from hW)
    have hLog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
    have hPos : 0 < d W := Real.rpow_pos_of_pos hW' _
    let A := {x : Fin W → ℝ | d W ≤ |powerAverage 1 x - 1|}
    let B := {x : Fin W → ℝ | 2 * Real.log W < finiteRealMaximum W x}
    have hSub : {x | ε < dist (centeredExponentialMaximum W x)
        (centeredSphericalMaximum W (normalizeCoordinateWeights x))} ⊆ A ∪ B := by
      intro x hx
      by_contra hn
      have hA : |powerAverage 1 x - 1| ≤ d W := le_of_lt (not_le.mp fun h ↦ hn (Or.inl h))
      have hB : finiteRealMaximum W x ≤ 2 * Real.log W := le_of_not_gt fun h ↦ hn (Or.inr h)
      have h := abs_centeredSphericalMaximum_normalize_sub_le hW x hPos.le hSmall.le hA hB
      change ε < dist (centeredExponentialMaximum W x) (centeredSphericalMaximum W (normalizeCoordinateWeights x)) at hx
      rw [Real.dist_eq, abs_sub_comm] at hx
      exact (hx.trans_le h).not_gt hE
    have hA : (unitExpSample W).real A ≤ (W : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h := measureReal_unitExpSample_averageDeviation_le hW hPos
      refine h.trans_eq ?_
      have hPow : d W ^ 2 = (W : ℝ) ^ (-(1 / 2 : ℝ)) := by
        unfold d
        rw [← Real.rpow_mul_natCast hW'.le]
        norm_num
      have hInv : (W : ℝ)⁻¹ = (W : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hW'.le, Real.rpow_one]
      rw [hPow, hInv, ← Real.rpow_sub hW']
      norm_num
    have hB : (unitExpSample W).real B ≤ (W : ℝ) ^ (-(1 : ℝ)) := by
      have h := measureReal_unitExpSample_maximum_gt_le (t := 2 * Real.log (W : ℝ)) hW (mul_nonneg (by norm_num) hLog)
      refine h.trans_eq ?_
      rw [show -(2 * Real.log (W : ℝ)) = -Real.log (W : ℝ) + -Real.log (W : ℝ) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hW', Real.rpow_neg hW'.le, Real.rpow_one]
      field_simp
    exact (measureReal_mono hSub).trans ((measureReal_union_le A B).trans (add_le_add hA hB))
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro a ha
  filter_upwards [hBound, hRate.eventually (gt_mem_nhds ha)] with W hW hR
  exact hW.trans_lt hR

theorem tendsto_centeredSphericalMaximumLaw :
    Tendsto centeredSphericalMaximumLaw atTop (𝓝 standardGumbelLaw) := by
  let hF := measurable_centeredExponentialMaximum
  have hG W : Measurable (centeredSphericalMaximum W ∘ normalizeCoordinateWeights) :=
    (measurable_centeredSphericalMaximum W).comp (measurable_normalizeCoordinateWeights W)
  have h := tendsto_observationLaw_of_dist_tendsto_zero unitExpSample hF hG
    tendsto_centeredExponentialMaximumLaw tendsto_real_sphericalMaximumNormalizationError
  have hMap W : observationLaw (unitExpSample W) (hG W) = centeredSphericalMaximumLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitExpSample W).map (centeredSphericalMaximum W ∘ normalizeCoordinateWeights) =
      (sphericalCoordinateShareLaw W).map (centeredSphericalMaximum W)
    rw [← Measure.map_map (measurable_centeredSphericalMaximum W) (measurable_normalizeCoordinateWeights W),
      sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simpa only [hMap] using h

end NHBandPoisson
