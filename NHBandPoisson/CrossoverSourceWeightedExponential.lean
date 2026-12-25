module

public import NHBandPoisson.CrossoverSourceWeightedFourthMoment

/-! The full source exponential may be replaced by its orbital
approximation inside the weighted regular chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5300000 in
theorem tendsto_integral_weighted_crossoverSource_exp_sub_zero
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hW : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (A : ∀ j, Set (Ω j)) (hA : ∀ j, MeasurableSet (A j))
    (F G : ∀ j, Ω j → ℂ) (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    {B C K : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ B)
    (hMom : ∀ᶠ j in atTop,
      (∫⁻ x, ENNReal.ofReal (Real.exp (4 * (A j).indicator (fun x ↦ ‖F j x‖) x)) ∂ν j) ≤ ENNReal.ofReal C)
    (hBound : ∀ j x, x ∈ A j → ‖G j x‖ ≤ K)
    (hProb : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖F j x - G j x‖}) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, w j x * ‖(A j).indicator (fun x ↦ Complex.exp (F j x) - Complex.exp (G j x)) x‖
      ∂ν j) atTop (𝓝 0) := by
  let V j := (A j).indicator (fun x ↦ Complex.exp (F j x) - Complex.exp (G j x))
  have hV (j : ℕ) : Measurable (V j) :=
    ((Complex.continuous_exp.measurable.comp (hF j)).sub (Complex.continuous_exp.measurable.comp (hG j))).indicator (hA j)
  have hVProb (ε : ℝ) (hε : 0 < ε) : Tendsto (fun j ↦ (ν j).real {x | ε < ‖V j x‖}) atTop (𝓝 0) := by
    let S := Metric.closedBall (0 : ℂ) (K + 1)
    have hS : IsCompact S := isCompact_closedBall _ _
    obtain ⟨d, hd, hExp⟩ := Metric.uniformContinuousOn_iff.mp
      (hS.uniformContinuousOn_of_continuous Complex.continuous_exp.continuousOn) ε hε
    let r := min (1 : ℝ) (d / 2)
    have hr : 0 < r := lt_min zero_lt_one (half_pos hd)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) (hProb r hr)
    refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
    have hxA : x ∈ A j := by
      by_contra hn
      have h0 : V j x = 0 := Set.indicator_of_notMem hn _
      change ε < ‖V j x‖ at hx
      rw [h0, norm_zero] at hx
      exact not_lt_of_ge hε.le hx
    refine ⟨hxA, ?_⟩
    by_contra h
    have hD : ‖F j x - G j x‖ ≤ r := le_of_not_gt h
    have hG' : G j x ∈ S := mem_closedBall_zero_iff.mpr
      ((hBound j x hxA).trans (le_add_of_nonneg_right zero_le_one))
    have hF' : F j x ∈ S := by
      apply mem_closedBall_zero_iff.mpr
      rw [← sub_add_cancel (F j x) (G j x)]
      exact (norm_add_le _ _).trans ((add_le_add
        (hD.trans (min_le_left _ _)) (hBound j x hxA)).trans_eq (add_comm _ _))
    have hDist : dist (F j x) (G j x) < d := by
      rw [dist_eq_norm]
      exact (hD.trans (min_le_right _ _)).trans_lt (half_lt_self hd)
    have hSmall := hExp (F j x) hF' (G j x) hG' hDist
    change ε < ‖V j x‖ at hx
    rw [dist_eq_norm] at hSmall
    exact (not_lt_of_ge hSmall.le) (by simpa only [V, Set.indicator_of_mem hxA] using hx)
  let C₀ := 16 * (C + Real.exp (4*K))
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hFourth : ∀ᶠ j in atTop, Integrable (fun x ↦ ‖V j x‖^4) (ν j) ∧
      (∫ x, ‖V j x‖^4 ∂ν j) ≤ C₀ := by
    filter_upwards [hMom] with j hj
    let R (x : Ω j) := Real.exp (4 * (A j).indicator (fun x ↦ ‖F j x‖) x)
    have hR : Measurable R := (((hF j).norm.indicator (hA j)).const_mul 4).exp
    have hR₀ (x : Ω j) : 0 ≤ R x := Real.exp_nonneg _
    have hRI : Integrable R (ν j) := by
      refine ⟨hR.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp only [Real.enorm_eq_ofReal (hR₀ _)]
      exact hj.trans_lt ENNReal.ofReal_lt_top
    have hRC : (∫ x, R x ∂ν j) ≤ C := by
      apply (ENNReal.ofReal_le_ofReal_iff hC).mp
      rw [ofReal_integral_eq_lintegral_ofReal hRI (ae_of_all _ hR₀)]
      exact hj
    let H (x : Ω j) := 16 * (R x + Real.exp (4*K))
    have hH : Integrable H (ν j) := (hRI.add (integrable_const _)).const_mul _
    have hPoint (x : Ω j) : ‖V j x‖^4 ≤ H x := by
      by_cases hx : x ∈ A j
      · have hR' : R x = Real.exp (4 * ‖F j x‖) := by simp only [R, Set.indicator_of_mem hx]
        rw [show V j x = Complex.exp (F j x) - Complex.exp (G j x) from Set.indicator_of_mem hx _]
        let a := Real.exp ‖F j x‖
        let b := Real.exp K
        have ha : 0 ≤ a := Real.exp_nonneg _
        have hb : 0 ≤ b := Real.exp_nonneg _
        have hN (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr (Complex.re_le_norm _)
        have hx' : ‖Complex.exp (F j x) - Complex.exp (G j x)‖ ≤ 2 * max a b :=
          (norm_sub_le _ _).trans (((add_le_add (hN _) ((hN _).trans (Real.exp_le_exp.mpr (hBound j x hx)))).trans
            (add_le_add (le_max_left _ _) (le_max_right _ _))).trans_eq (two_mul _).symm)
        refine (pow_le_pow_left₀ (norm_nonneg _) hx' 4).trans ?_
        have hMax : (max a b)^4 ≤ a^4+b^4 := by
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]
            exact le_add_of_nonneg_left (pow_nonneg ha _)
          · rw [max_eq_left hba]
            exact le_add_of_nonneg_right (pow_nonneg hb _)
        unfold H a b at *
        rw [hR', mul_pow]
        norm_num only [show (2:ℝ)^4 = 16 by norm_num]
        exact mul_le_mul_of_nonneg_left (by simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hMax) (by norm_num)
      · rw [show V j x = 0 from Set.indicator_of_notMem hx _, norm_zero, zero_pow (by decide : (4:ℕ) ≠ 0)]
        exact mul_nonneg (by norm_num) (add_nonneg (hR₀ _) (Real.exp_nonneg _))
    have hI : Integrable (fun x ↦ ‖V j x‖^4) (ν j) := hH.mono' ((hV j).norm.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hPoint x)
    refine ⟨hI, (integral_mono hI hH hPoint).trans ?_⟩
    change (∫ x, 16 * (R x + Real.exp (4*K)) ∂ν j) ≤ C₀
    rw [integral_const_mul, integral_add hRI (integrable_const _)]
    simpa [C₀] using mul_le_mul_of_nonneg_left (add_le_add hRC (le_rfl : Real.exp (4*K) ≤ _)) (by norm_num : (0:ℝ) ≤ 16)
  exact tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth ν w hW hw V hV hB hC₀ hSq hFourth hVProb

end NHBandPoisson
