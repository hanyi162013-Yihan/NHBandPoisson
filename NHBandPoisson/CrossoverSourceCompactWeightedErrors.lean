module

public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! Bounded source errors that vanish in heat-bridge probability also
vanish after integration against square-bounded chart likelihoods. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_crossoverSource_weighted_norm_zero
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hW : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (F : ∀ j, Ω j → ℂ) (hF : ∀ j, Measurable (F j))
    {B C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ j x, ‖F j x‖ ≤ B)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ C)
    (hProb : ∀ e > 0, Tendsto (fun j ↦ (ν j).real {x | e < ‖F j x‖}) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, w j x * ‖F j x‖ ∂ν j) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun q hq ↦ .of_forall fun j ↦ hq.trans_le (integral_nonneg fun x ↦
    mul_nonneg (hw j x) (norm_nonneg _)), ?_⟩
  intro q hq
  let e := q / (2 * (C + 1))
  have he : 0 < e := by unfold e; positivity
  let A j : Set (Ω j) := {x | e < ‖F j x‖}
  have hA (j : ℕ) : MeasurableSet (A j) := measurableSet_lt measurable_const (hF j).norm
  have hTail := tendsto_integral_crossoverSource_weighted_event_zero ν w hW hw A hC hSq (hProb e he)
  have hTail' : Tendsto (fun j ↦ B * ∫ x in A j, w j x ∂ν j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTail.const_mul B
  filter_upwards [hSq, hTail'.eventually_lt_const (show 0 < q/2 by positivity)] with j hj hJ
  have hI : Integrable (w j) (ν j) := ((memLp_two_iff_integrable_sq
    (hW j).aestronglyMeasurable).mpr hj.1).integrable (by norm_num)
  have hFirst : (∫ x, w j x ∂ν j) ≤ C + 1 := by
    have hPoint (x : Ω j) : w j x ≤ (w j x)^2 + 1 := by
      nlinarith only [sq_nonneg (w j x - 1), sq_nonneg (w j x)]
    have hBound := integral_mono hI (hj.1.add (integrable_const (1 : ℝ))) hPoint
    change (∫ x, w j x ∂ν j) ≤ ∫ x, (w j x)^2 + (1 : ℝ) ∂ν j at hBound
    rw [integral_add hj.1 (integrable_const (1 : ℝ))] at hBound
    exact hBound.trans (by simpa using add_le_add hj.2 (le_rfl : (1 : ℝ) ≤ 1))
  have hF' : Integrable (fun x ↦ w j x * ‖F j x‖) (ν j) := by
    apply (hI.const_mul B).mono'
    · exact ((hW j).mul (hF j).norm).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw j x) (norm_nonneg _)), mul_comm (w j x)]
        exact mul_le_mul_of_nonneg_right (hNorm j x) (hw j x)
  let V (x : Ω j) := e * w j x + B * (A j).indicator (w j) x
  have hV : Integrable V (ν j) := (hI.const_mul e).add ((hI.indicator (hA j)).const_mul B)
  have hPoint (x : Ω j) : w j x * ‖F j x‖ ≤ V x := by
    by_cases hx : x ∈ A j
    · unfold V
      rw [Set.indicator_of_mem hx, mul_comm (w j x)]
      exact (mul_le_mul_of_nonneg_right (hNorm j x) (hw j x)).trans
        (le_add_of_nonneg_left (mul_nonneg he.le (hw j x)))
    · have hL : ‖F j x‖ ≤ e := le_of_not_gt hx
      unfold V
      rw [Set.indicator_of_notMem hx, mul_zero, add_zero, mul_comm (w j x)]
      exact mul_le_mul_of_nonneg_right hL (hw j x)
  have hCompare := integral_mono hF' hV hPoint
  unfold V at hCompare
  rw [integral_add (hI.const_mul e) ((hI.indicator (hA j)).const_mul B), integral_const_mul,
    integral_const_mul, integral_indicator (hA j)] at hCompare
  have hEq : e * (C + 1) = q / 2 := by unfold e; field_simp
  have hE := (mul_le_mul_of_nonneg_left hFirst he.le).trans_eq hEq
  exact hCompare.trans_lt (by linarith only [hE, hJ])

end NHBandPoisson
