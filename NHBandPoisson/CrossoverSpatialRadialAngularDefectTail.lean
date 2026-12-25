module

public import NHBandPoisson.CrossoverSpatialShiftedRadialTail
public import NHBandPoisson.CrossoverSpatialAngularSuppression

/-! The shifted Wishart defect estimate absorbs a small exponential
penalty at each exceptional radial site, as well as the polynomial row cost. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverWishartRadiusDefectWeightWithPenalty (r A t : ℝ) (p : ℕ) (R : M) : ℝ≥0∞ :=
  if r < ‖R - 1‖ then ENNReal.ofReal (Real.exp t * (A * (1 + ‖R‖)) ^ p) else 1

theorem measurable_crossoverWishartRadiusDefectWeightWithPenalty (r A t : ℝ) (p : ℕ) :
    Measurable (crossoverWishartRadiusDefectWeightWithPenalty (k := k) r A t p) := by
  apply Measurable.ite (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable))
  exacts [((((continuous_const.add continuous_norm).const_mul A).pow p).const_mul _).measurable.ennreal_ofReal,
    measurable_const]

set_option maxHeartbeats 2450000 in
theorem exists_tendsto_setLIntegral_crossoverWishartRadiusDefectWeightWithPenalty_shifted_zero
    (hk : 0 < k) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ α > 0, ∀ {B D : ℝ}, 0 ≤ B → 0 ≤ D →
    ∀ (W : ℕ → ℕ), Tendsto W atTop atTop → ∀ (J : ℕ → Type*) [∀ n, Fintype (J n)],
    (∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (W n : ℝ)) →
    ∀ (Δ : ℕ → M), Tendsto Δ atTop (𝓝 0) → ∀ t : ℕ → ℝ,
    (∀ᶠ n in atTop, t n ≤ α * (W n : ℝ)) →
    Tendsto (fun n => ∫⁻ S : J n → M in crossoverWishartRadiusBadSet r,
      ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (B * (1 + Fintype.card (J n)) ^ 2) (t n) p (S i)
        ∂Measure.pi (fun _ : J n => (ginibreScaledWishartLaw (W n : ℝ) (W n) k).map (fun R => R - Δ n)))
      atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hFar⟩ := exists_crossoverWishartRadius_far_power_bound hk p (half_pos hr)
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro B D hB hD W hW J _ hRatio Δ hΔ t ht
  let μ n := ginibreScaledWishartLaw (W n : ℝ) (W n) k
  let ν n := (μ n).map (fun R => R - Δ n)
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := isProbabilityMeasure_ginibreScaledWishartLaw_self k (W n)
  let _ (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_id.sub continuous_const).measurable.aemeasurable).mpr inferInstance
  let E := {R : M | r < ‖R - 1‖}
  let E' := {R : M | r / 2 < ‖R - 1‖}
  let A n := B * (1 + (Fintype.card (J n) : ℝ)) ^ 2
  let f n := crossoverWishartRadiusDefectWeightWithPenalty (k := k) r (A n) (t n) p
  let e n := (2 * A n) ^ p * (C * Real.exp (-(c / 2) * (W n : ℝ)))
  have hA (n : ℕ) : 0 ≤ A n := by positivity
  have he (n : ℕ) : 0 ≤ e n := by positivity
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  have hNorm : Tendsto (fun n => ‖Δ n‖) atTop (𝓝 0) := by simpa only [norm_zero] using hΔ.norm
  have hSingle : ∀ᶠ n in atTop, (∫⁻ R in E, f n R ∂ν n) ≤ ENNReal.ofReal (e n) := by
    filter_upwards [hNorm.eventually_lt_const (half_pos hr), hNorm.eventually_lt_const zero_lt_one, ht,
      hW.eventually_ge_atTop k, hW.eventually_ge_atTop (4 * p)] with n hΔr hΔ₁ hn hkW hpW
    let a := ENNReal.ofReal (Real.exp (t n) * (2 * A n) ^ p)
    let T (R : M) := R - Δ n
    have hT : Measurable T := (continuous_id.sub continuous_const).measurable
    have hFn : Measurable (f n) := measurable_crossoverWishartRadiusDefectWeightWithPenalty _ _ _ _
    have hE' : MeasurableSet E' := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
    rw [← lintegral_indicator hE, show ν n = (μ n).map T from rfl, lintegral_map (hFn.indicator hE) hT]
    calc
      _ ≤ ∫⁻ R, E'.indicator (fun R => a * ENNReal.ofReal ((1 + ‖R‖) ^ p)) R ∂μ n := by
        apply lintegral_mono
        intro R
        change E.indicator (f n) (T R) ≤ E'.indicator _ R
        by_cases hR : T R ∈ E
        · have hR' : R ∈ E' := by
            have hTriangle := norm_sub_le (R - 1) (Δ n)
            rw [show R - 1 - Δ n = R - Δ n - 1 by abel] at hTriangle
            change r < ‖R - Δ n - 1‖ at hR
            change r / 2 < ‖R - 1‖
            linarith only [hTriangle, hΔr, hR]
          have hBound : A n * (1 + ‖T R‖) ≤ (2 * A n) * (1 + ‖R‖) := by
            have hTriangle := norm_sub_le R (Δ n)
            have h : 1 + ‖T R‖ ≤ 2 * (1 + ‖R‖) := by
              change 1 + ‖R - Δ n‖ ≤ _
              linarith only [hTriangle, hΔ₁, norm_nonneg R]
            exact (mul_le_mul_of_nonneg_left h (hA n)).trans_eq (by ring)
          rw [indicator_of_mem hR, indicator_of_mem hR', show f n (T R) =
            ENNReal.ofReal (Real.exp (t n) * (A n * (1 + ‖T R‖)) ^ p) from ite_eq_left hR]
          unfold a
          rw [← ENNReal.ofReal_mul (by positivity), show
            (Real.exp (t n) * (2 * A n) ^ p) * (1 + ‖R‖) ^ p =
              Real.exp (t n) * ((2 * A n) * (1 + ‖R‖)) ^ p by simp only [mul_pow, mul_assoc]]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hBound p) (Real.exp_nonneg _))
        · rw [indicator_of_notMem hR]
          exact zero_le
      _ ≤ a * ENNReal.ofReal (C * Real.exp (-c * (W n : ℝ))) := by
        rw [lintegral_indicator hE', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hFar (W n) hkW hpW)
      _ ≤ ENNReal.ofReal (e n) := by
        unfold a e
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (2 * A n) ^ p * (C * Real.exp (t n - c * (W n : ℝ))) := by
            rw [sub_eq_add_neg, Real.exp_add]
            ring
          _ ≤ _ := by gcongr; linarith only [hn]
  have hRate : Tendsto (fun n => (Fintype.card (J n) : ℝ) * e n) atTop (𝓝 0) := by
    let K := D * C * (2 * B * (1 + D) ^ 2) ^ p
    let u n := K * ((W n : ℝ) ^ (2 * p + 1) * Real.exp (-(c / 2) * (W n : ℝ)))
    have hW' : Tendsto (fun n => (W n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [u, Real.rpow_natCast, mul_zero, Function.comp_apply] using
        (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * p + 1 : ℕ) : ℝ) (c / 2) (half_pos hc)).comp hW').const_mul K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (.of_forall fun n => by positivity) ?_
    filter_upwards [hRatio, hW.eventually_ge_atTop 1] with n hn hn₁
    have hW₁ : (1 : ℝ) ≤ W n := by exact_mod_cast hn₁
    have hJ : 1 + (Fintype.card (J n) : ℝ) ≤ (1 + D) * (W n : ℝ) := by nlinarith only [hn, hW₁]
    have hA' : 2 * A n ≤ (2 * B) * ((1 + D) * (W n : ℝ)) ^ 2 := by
      simpa only [A, mul_assoc] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJ 2) (show 0 ≤ 2 * B by positivity)
    calc
      _ ≤ (D * (W n : ℝ)) * (((2 * B) * ((1 + D) * (W n : ℝ)) ^ 2) ^ p *
          (C * Real.exp (-(c / 2) * (W n : ℝ)))) := by unfold e; gcongr
      _ = u n := by
        unfold u K
        rw [mul_pow (1 + D), ← mul_assoc (2 * B), mul_pow, ← pow_mul, pow_succ]
        ring
  exact tendsto_setLIntegral_pi_product_rareDefect_zero J ν E hE f
    (fun _ => measurable_crossoverWishartRadiusDefectWeightWithPenalty _ _ _ _)
    (fun _ _ hx => ite_eq_right hx) e he hSingle hRate

theorem prod_crossoverWishartRadiusDefectWeightWithPenalty_eq {l p : ℕ}
    (r A t : ℝ) (hA : 0 ≤ A) (R : Fin (l + 1) → M) :
    let D := crossoverWishartRadiusDefectSites r R
    (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r A t p (R i)) =
      ENNReal.ofReal ((Real.exp t) ^ D.card * ∏ i ∈ D, (A * (1 + ‖R i‖)) ^ p) := by
  classical
  intro D
  have hFactor (i : Fin (l + 1)) :
      crossoverWishartRadiusDefectWeightWithPenalty r A t p (R i) =
        if i ∈ D then ENNReal.ofReal (Real.exp t * (A * (1 + ‖R i‖)) ^ p) else 1 := by
    have hMem : i ∈ D ↔ r < ‖R i - 1‖ := by
      simp [D, crossoverWishartRadiusDefectSites, crossoverWishartRadiusDefect]
    simp only [crossoverWishartRadiusDefectWeightWithPenalty, hMem]
  simp_rw [hFactor]
  rw [← Finset.prod_filter, show Finset.univ.filter (· ∈ D) = D from by ext i; simp]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib, Finset.prod_const]

theorem exists_tendsto_crossoverWishartRadiusDefects_with_angular_penalty
    (hk : 0 < k) (p : ℕ) {r δ qMax : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hq : 0 ≤ qMax) :
    ∃ c > 0, c ≤ (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18 ∧
    ∀ {B D : ℝ}, 0 ≤ B → 0 ≤ D →
    ∀ (W : ℕ → ℕ), Tendsto W atTop atTop → ∀ (J : ℕ → Type*) [∀ n, Fintype (J n)],
    (∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (W n : ℝ)) →
    ∀ (Δ : ℕ → M), Tendsto Δ atTop (𝓝 0) →
    Tendsto (fun n => ∫⁻ S : J n → M in crossoverWishartRadiusBadSet r,
      ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r (B * (1 + Fintype.card (J n)) ^ 2)
        (c * ((W n - k : ℕ) : ℝ) * (8 * (k : ℝ) ^ 2)) p (S i)
        ∂Measure.pi (fun _ : J n => (ginibreScaledWishartLaw (W n : ℝ) (W n) k).map (fun R => R - Δ n)))
      atTop (𝓝 0) := by
  obtain ⟨α, hα, hTail⟩ := exists_tendsto_setLIntegral_crossoverWishartRadiusDefectWeightWithPenalty_shifted_zero hk p hr
  let γ := 8 * (k : ℝ) ^ 2
  have hγ : 0 < γ := by unfold γ; exact mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hk) _)
  let c₀ := (δ / (δ + qMax)) ^ k * Real.exp (-(8 * (k : ℝ) ^ 2) / 18) / 18
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  let c := min c₀ (α / γ)
  have hc : 0 < c := lt_min hc₀ (div_pos hα hγ)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro B D hB hD W hW J _ hRatio Δ hΔ
  refine hTail hB hD W hW J hRatio Δ hΔ _ (.of_forall fun n => ?_)
  have hC : c * γ ≤ α := (le_div_iff₀ hγ).mp (min_le_right _ _)
  have hNW : (((W n - k : ℕ) : ℝ)) ≤ (W n : ℝ) := by exact_mod_cast Nat.sub_le (W n) k
  calc
    _ = (c * γ) * ((W n - k : ℕ) : ℝ) := by unfold γ; ring
    _ ≤ α * (W n : ℝ) := mul_le_mul hC hNW (Nat.cast_nonneg _) hα.le

end NHBandPoisson
