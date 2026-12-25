module

public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment

/-! Uniform second moments of the actual compact chart likelihood
allow events of vanishing heat-bridge probability to be discarded in
weighted source limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_crossoverSource_weighted_event_zero
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hMeas : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (A : ∀ j, Set (Ω j)) {C : ℝ} (hC : 0 ≤ C)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ C)
    (hTail : Tendsto (fun j ↦ (ν j).real (A j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x in A j, w j x ∂ν j) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact .of_forall fun j ↦ hu.trans_le (integral_nonneg fun x ↦ hw j x)
  · intro ε hε
    let K := 2 * C / ε + 1
    have hK : 0 < K := by unfold K; positivity
    have hCA : C / K ≤ ε / 2 := by
      rw [div_le_iff₀ hK]
      have hEq : ε * K = 2 * C + ε := by unfold K; field_simp
      linarith only [hEq, hε]
    have hεK : 0 < (ε / 2) / K := div_pos (half_pos hε) hK
    filter_upwards [hSq, hTail.eventually_lt_const hεK] with j hj hA'
    have hI : Integrable (w j) (ν j) := ((memLp_two_iff_integrable_sq
      (hMeas j).aestronglyMeasurable).mpr hj.1).integrable (by norm_num)
    have hAbs : Integrable (fun x ↦ (w j x)^2 / K) (ν j) := hj.1.div_const _
    have hUpper (x : Ω j) : w j x ≤ K + (w j x)^2 / K := by
      by_cases h : w j x ≤ K
      · exact h.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hK.le))
      have h' : w j x * K ≤ (w j x)^2 := by
        rw [pow_two, mul_comm (w j x) K]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (hw j x)
      exact ((le_div_iff₀ hK).mpr h').trans (le_add_of_nonneg_left hK.le)
    have hMono := integral_mono (hI.integrableOn (s := A j))
      (((integrable_const K).add hAbs).integrableOn (s := A j)) hUpper
    have hBound : (∫ x in A j, w j x ∂ν j) ≤ K * (ν j).real (A j) + C / K := by
      refine hMono.trans ?_
      change (∫ x in A j, K + (w j x)^2 / K ∂ν j) ≤ _
      rw [integral_add (integrable_const _) hAbs.integrableOn]
      have hConst : (∫ _x in A j, K ∂ν j) = K * (ν j).real (A j) := by
        simp [measureReal_def, Measure.restrict_apply, mul_comm]
      rw [hConst, integral_div]
      refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hK.le)
      exact (setIntegral_le_integral hj.1 (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hj.2
    have hSmall : K * (ν j).real (A j) < ε / 2 := by
      simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hA'
    exact hBound.trans_lt (by linarith only [hSmall, hCA])

end NHBandPoisson
