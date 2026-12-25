module

public import NHBandPoisson.CrossoverCompactWeightedTestLimit

/-! Fourth-moment control of a source error upgrades its convergence
in probability to convergence of the modulus under a square-bounded
likelihood weight. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2800000 in
theorem tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hW : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (F : ∀ j, Ω j → ℂ) (hF : ∀ j, Measurable (F j))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ B)
    (hFourth : ∀ᶠ j in atTop, Integrable (fun x ↦ ‖F j x‖^4) (ν j) ∧
      (∫ x, ‖F j x‖^4 ∂ν j) ≤ C)
    (hProb : ∀ e > 0, Tendsto (fun j ↦ (ν j).real {x | e < ‖F j x‖}) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, w j x * ‖F j x‖ ∂ν j) atTop (𝓝 0) := by
  let g j (x : Ω j) := ‖F j x‖^2
  have hg (j : ℕ) : Measurable (g j) := (hF j).norm.pow_const 2
  have hg₀ j x : 0 ≤ g j x := sq_nonneg _
  have hG (ε : ℝ) (hε : 0 < ε) : Tendsto (fun j ↦ (ν j).real {x | ε < ‖g j x - 0‖}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_)
      (hProb (Real.sqrt ε) (Real.sqrt_pos.mpr hε))
    refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
    change ε < ‖g j x - 0‖ at hx
    rw [sub_zero, Real.norm_of_nonneg (hg₀ j x)] at hx
    by_contra h
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) 2
    rw [Real.sq_sqrt hε.le] at hSq
    exact (not_lt_of_ge hSq) hx
  have hG₂ : ∀ᶠ j in atTop, Integrable (fun x ↦ ‖g j x - 0‖^2) (ν j) ∧
      (∫ x, ‖g j x - 0‖^2 ∂ν j) ≤ C := by
    filter_upwards [hFourth] with j hj
    have he (x : Ω j) : ‖g j x - 0‖^2 = ‖F j x‖^4 := by
      rw [sub_zero, Real.norm_of_nonneg (hg₀ j x)]
      unfold g
      ring
    simpa only [he] using hj
  have hGMean := tendsto_integral_norm_sub_const_of_probability_of_sq ν g 0 hg hG hC hG₂
  have hSmall : Tendsto (fun j ↦ ∫ x, g j x ∂ν j) atTop (𝓝 0) := by
    simpa only [sub_zero, Real.norm_of_nonneg (hg₀ _ _)] using hGMean
  apply tendsto_order.mpr
  refine ⟨fun q hq ↦ .of_forall fun j ↦ hq.trans_le
    (integral_nonneg fun x ↦ mul_nonneg (hw j x) (norm_nonneg _)), ?_⟩
  intro q hq
  let ε := q / (2 * (B + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hEq : ε * (B + 1) = q / 2 := by unfold ε; field_simp
  have hScaled : Tendsto (fun j ↦ (4*ε)⁻¹ * ∫ x, g j x ∂ν j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul ((4*ε)⁻¹)
  filter_upwards [hSq, hFourth, hScaled.eventually_lt_const (half_pos hq)] with j hj hFj hLimit
  have hI : Integrable (g j) (ν j) := by
    apply ((hFj.1.add (integrable_const (1 : ℝ)))).mono' (hg j).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hg₀ j x)]
      change ‖F j x‖^2 ≤ ‖F j x‖^4 + 1
      nlinarith only [sq_nonneg (‖F j x‖^2 - 1), sq_nonneg ‖F j x‖]
  let H (x : Ω j) := ε * (w j x)^2 + (4*ε)⁻¹ * g j x
  have hH : Integrable H (ν j) := (hj.1.const_mul _).add (hI.const_mul _)
  have hPoint (x : Ω j) : w j x * ‖F j x‖ ≤ H x := by
    unfold H g
    apply le_of_mul_le_mul_right _ (show 0 < 4*ε by positivity)
    have hInv : ((4 * ε)⁻¹ * ‖F j x‖ ^ 2) * (4*ε) = ‖F j x‖^2 := by field_simp
    rw [add_mul, hInv]
    nlinarith only [sq_nonneg (2*ε*w j x - ‖F j x‖)]
  have hIF : Integrable (fun x ↦ w j x * ‖F j x‖) (ν j) := hH.mono'
    ((hW j).mul (hF j).norm).aestronglyMeasurable <|
      ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (mul_nonneg (hw j x) (norm_nonneg _))]; exact hPoint x
  have hCompare := integral_mono hIF hH hPoint
  unfold H at hCompare
  rw [integral_add (hj.1.const_mul ε) (hI.const_mul _), integral_const_mul, integral_const_mul] at hCompare
  have hFirst := (mul_le_mul_of_nonneg_left (hj.2.trans (le_add_of_nonneg_right zero_le_one)) hε.le).trans_eq hEq
  exact hCompare.trans_lt (by linarith only [hFirst, hLimit])

end NHBandPoisson
