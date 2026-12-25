module

public import NHBandPoisson.CrossoverSourcePositiveWeightedCost

/-! Upper exponential moments suffice for replacing real exponents
when the limiting exponent is nonpositive. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

private theorem abs_crossoverSource_exp_sub_le_of_le_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    |Real.exp x-Real.exp y| ≤ Real.exp 1*|x-y| := by
  have h := abs_crossoverSource_exp_neg_sub_le_abs (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have he : Real.exp x-Real.exp y = Real.exp 1*(Real.exp (-(1-x))-Real.exp (-(1-y))) := by
    rw [mul_sub,← Real.exp_add,← Real.exp_add,
      show (1:ℝ)+-(1-x) = x by ring, show (1:ℝ)+-(1-y) = y by ring]
  rw [he,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (Real.exp_nonneg _)
  rw [show (1:ℝ)-x-(1-y) = y-x by ring,abs_sub_comm]

set_option maxHeartbeats 6200000 in
theorem eventually_integrable_and_tendsto_crossoverSource_weighted_real_exp_sub_zero
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hW : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (A : ∀ j, Set (Ω j)) (hA : ∀ j, MeasurableSet (A j))
    (F G : ∀ j, Ω j → ℝ) (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    (hG₀ : ∀ j x, G j x ≤ 0) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ B)
    (hMom : ∀ᶠ j in atTop, (∫⁻ x in A j, ENNReal.ofReal (Real.exp (4*F j x)) ∂ν j) ≤ ENNReal.ofReal C)
    (hProb : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < |F j x-G j x|}) atTop (𝓝 0)) :
    let err (j : ℕ) (x : Ω j) := w j x * |(A j).indicator (fun x ↦ Real.exp (F j x)-Real.exp (G j x)) x|
    (∀ᶠ j in atTop, Integrable (err j) (ν j)) ∧
      Tendsto (fun j ↦ ∫ x, err j x ∂ν j) atTop (𝓝 0) := by
  intro err
  let d (j : ℕ) := (A j).indicator (fun x ↦ Real.exp (F j x)-Real.exp (G j x))
  let D (j : ℕ) (x : Ω j) : ℂ := (d j x:ℂ)
  have hD (j : ℕ) : Measurable (D j) := Complex.continuous_ofReal.measurable.comp
    (((hF j).exp.sub (hG j).exp).indicator (hA j))
  have hn (j : ℕ) (x : Ω j) : ‖D j x‖ = |d j x| := by unfold D; rw [Complex.norm_real,Real.norm_eq_abs]
  have hD' (j : ℕ) (x : Ω j) : ENNReal.ofReal (‖D j x‖^4) ≤ (A j).indicator
      (fun y ↦ ENNReal.ofReal (Real.exp (4*F j y)) + 1) x := by
    rw [hn]
    by_cases hx : x ∈ A j
    · simp only [d,Set.indicator_of_mem hx]
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one]
      apply ENNReal.ofReal_le_ofReal
      let a := Real.exp (F j x)
      let b := Real.exp (G j x)
      have ha : 0 ≤ a := Real.exp_nonneg _
      have hb : 0 ≤ b := Real.exp_nonneg _
      have hb' : b ≤ 1 := Real.exp_le_one_iff.mpr (hG₀ j x)
      have hMax : |a-b| ≤ max a b := by
        refine abs_le.mpr ⟨?_,?_⟩
        · linarith only [le_max_right a b,ha]
        · linarith only [le_max_left a b,hb]
      calc
        _ ≤ (max a b)^4 := pow_le_pow_left₀ (abs_nonneg _) hMax _
        _ ≤ a^4+1 := by
          rcases le_total a b with h | h
          · rw [max_eq_right h]
            exact (pow_le_pow_left₀ hb hb' 4).trans (by simp only [one_pow]; exact le_add_of_nonneg_left (pow_nonneg ha _))
          · rw [max_eq_left h]
            exact le_add_of_nonneg_right zero_le_one
        _ = _ := by unfold a; rw [← Real.exp_nat_mul]; norm_num
    · simp [d,hx]
  have hFour : ∀ᶠ j in atTop, Integrable (fun x ↦ ‖D j x‖^4) (ν j) ∧
      (∫ x, ‖D j x‖^4 ∂ν j) ≤ C+1 := by
    filter_upwards [hMom] with j hj
    have hI : (∫⁻ x, ENNReal.ofReal (‖D j x‖^4) ∂ν j) ≤ ENNReal.ofReal (C+1) := by
      refine (lintegral_mono (hD' j)).trans ?_
      rw [lintegral_indicator (hA j),lintegral_add_right _ measurable_const,
        lintegral_const,Measure.restrict_apply_univ,one_mul,ENNReal.ofReal_add hC zero_le_one,ENNReal.ofReal_one]
      exact add_le_add hj (prob_le_one)
    have h := integrable_nonneg_le_toReal_of_lintegral_ofReal_le ((hD j).norm.pow_const 4)
      (fun _ ↦ pow_nonneg (norm_nonneg _) _) ENNReal.ofReal_ne_top hI
    exact ⟨h.1,h.2.trans_eq (ENNReal.toReal_ofReal (by positivity))⟩
  have hP : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖D j x‖}) atTop (𝓝 0) := by
    intro ε hε
    let r := min 1 (ε/Real.exp 1)
    have hr : 0 < r := lt_min zero_lt_one (div_pos hε (Real.exp_pos _))
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) (hProb r hr)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have hAx : x ∈ A j := by
      by_contra h
      have h0 : D j x = 0 := by simp [D,d,h]
      exact (not_lt_of_ge hε.le) (by simpa only [h0,norm_zero] using (show ε < ‖D j x‖ from hx))
    refine ⟨hAx,?_⟩
    by_contra! hf
    have hFx : F j x ≤ 1 := by
      have h := (le_abs_self (F j x-G j x)).trans (hf.trans (min_le_left _ _))
      linarith only [h,hG₀ j x]
    have h := (abs_crossoverSource_exp_sub_le_of_le_one hFx ((hG₀ j x).trans zero_le_one)).trans
      (mul_le_mul_of_nonneg_left (hf.trans (min_le_right _ _)) (Real.exp_nonneg _))
    rw [mul_div_cancel₀ _ (Real.exp_pos (1:ℝ)).ne'] at h
    have h' : ε < |Real.exp (F j x)-Real.exp (G j x)| := by simpa only [hn,d,Set.indicator_of_mem hAx] using (show ε < ‖D j x‖ from hx)
    exact (not_lt_of_ge h) h'
  have h := tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth ν w hW hw D hD hB
    (show 0 ≤ C+1 by positivity) hSq hFour hP
  refine ⟨?_,by simpa only [hn,d,err] using h⟩
  filter_upwards [hSq,hFour] with j hj hk
  have hI : Integrable (fun x ↦ ‖D j x‖^2) (ν j) := by
    refine (hk.1.add (integrable_const (1:ℝ))).mono' ((hD j).norm.pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖D j x‖^2 ≤ ‖D j x‖^4+1
      nlinarith only [sq_nonneg (‖D j x‖^2-1),sq_nonneg ‖D j x‖]
  have hd := (memLp_two_iff_integrable_sq (hD j).norm.aestronglyMeasurable).mpr hI
  have hwi := (memLp_two_iff_integrable_sq (hW j).aestronglyMeasurable).mpr hj.1
  have hi : Integrable (fun x ↦ w j x*‖D j x‖) (ν j) := hwi.integrable_mul hd
  simpa only [hn,d,err] using hi

theorem tendsto_integral_weighted_crossoverSource_real_exp_sub_zero
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ) (hW : ∀ j, Measurable (w j)) (hw : ∀ j x, 0 ≤ w j x)
    (A : ∀ j, Set (Ω j)) (hA : ∀ j, MeasurableSet (A j))
    (F G : ∀ j, Ω j → ℝ) (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    (hG₀ : ∀ j x, G j x ≤ 0) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hSq : ∀ᶠ j in atTop, Integrable (fun x ↦ (w j x)^2) (ν j) ∧
      (∫ x, (w j x)^2 ∂ν j) ≤ B)
    (hMom : ∀ᶠ j in atTop, (∫⁻ x in A j, ENNReal.ofReal (Real.exp (4*F j x)) ∂ν j) ≤ ENNReal.ofReal C)
    (hProb : ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < |F j x-G j x|}) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, w j x * |(A j).indicator (fun x ↦ Real.exp (F j x)-Real.exp (G j x)) x|
      ∂ν j) atTop (𝓝 0) :=
  (eventually_integrable_and_tendsto_crossoverSource_weighted_real_exp_sub_zero
    ν w hW hw A hA F G hF hG hG₀ hB hC hSq hMom hProb).2

end NHBandPoisson
