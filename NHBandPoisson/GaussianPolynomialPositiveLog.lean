module

public import NHBandPoisson.GaussianLogNorm
public import NHBandPoisson.GaussianJoiningBondMoment

/-! Positive log growth of polynomial evaluations under independent
Gaussian samples. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

noncomputable def positiveLogNorm (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log ‖x‖)

theorem measurable_positiveLogNorm : Measurable positiveLogNorm :=
  ENNReal.measurable_ofReal.comp (Real.measurable_log.comp continuous_norm.measurable)

theorem positiveLogNorm_eq_logMax (x : ℂ) :
    positiveLogNorm x=ENNReal.ofReal (Real.log (max 1 ‖x‖)) := by
  unfold positiveLogNorm
  by_cases hx : ‖x‖≤1
  · rw [max_eq_left hx,Real.log_one,ENNReal.ofReal_zero]
    exact ENNReal.ofReal_eq_zero.mpr (Real.log_nonpos (norm_nonneg _) hx)
  · rw [max_eq_right (le_of_not_ge hx)]

theorem positiveLogNorm_mul_le (x y : ℂ) :
    positiveLogNorm (x*y)≤positiveLogNorm x+positiveLogNorm y := by
  simp only [positiveLogNorm_eq_logMax,norm_mul]
  let a := max 1 ‖x‖
  let b := max 1 ‖y‖
  have ha : 1≤a := le_max_left ..
  have hb : 1≤b := le_max_left ..
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hx : max 1 (‖x‖*‖y‖)≤a*b := max_le
    (by simpa using mul_le_mul ha hb zero_le_one ha0.le)
    (mul_le_mul (le_max_right ..) (le_max_right ..) (norm_nonneg _) ha0.le)
  refine (ENNReal.ofReal_le_ofReal (Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) hx)).trans_eq ?_
  rw [Real.log_mul ha0.ne' hb0.ne',ENNReal.ofReal_add (Real.log_nonneg ha) (Real.log_nonneg hb)]

theorem positiveLogNorm_add_le (x y : ℂ) :
    positiveLogNorm (x+y)≤ENNReal.ofReal (Real.log 2)+positiveLogNorm x+positiveLogNorm y := by
  simp only [positiveLogNorm_eq_logMax]
  let a := max 1 ‖x‖
  let b := max 1 ‖y‖
  have ha : 1≤a := le_max_left ..
  have hb : 1≤b := le_max_left ..
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hAB : 1≤a*b := by simpa using mul_le_mul ha hb zero_le_one ha0.le
  have hx : max 1 ‖x+y‖≤2*(a*b) := by
    apply max_le
    · linarith
    · have hX : ‖x‖≤a := le_max_right ..
      have hY : ‖y‖≤b := le_max_right ..
      refine (norm_add_le x y).trans ((add_le_add hX hY).trans ?_)
      have h1 : a≤a*b := le_mul_of_one_le_right ha0.le hb
      have h2 : b≤a*b := le_mul_of_one_le_left hb0.le ha
      linarith
  refine (ENNReal.ofReal_le_ofReal (Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) hx)).trans_eq ?_
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (mul_ne_zero ha0.ne' hb0.ne'),
    Real.log_mul ha0.ne' hb0.ne',
    ENNReal.ofReal_add (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      (add_nonneg (Real.log_nonneg ha) (Real.log_nonneg hb)),
    ENNReal.ofReal_add (Real.log_nonneg ha) (Real.log_nonneg hb),add_assoc]

theorem lintegral_positiveLogNorm_entryLaw_lt_top (W : ℕ) :
    (∫⁻ z, positiveLogNorm z ∂entryLaw W)<⊤ := by
  have h (z : ℂ) : positiveLogNorm z≤1+ENNReal.ofReal (‖z‖^2) := by
    rw [positiveLogNorm,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : z=0
    · simp [hz]
    · have hLog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hz)
      nlinarith [sq_nonneg (‖z‖-1)]
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_entryLaw_norm_sq]
  exact ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩

theorem lintegral_positiveLogNorm_mvPolynomial_lt_top {I : Type*} [Fintype I]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : (∫⁻ z, positiveLogNorm z ∂μ)<⊤)
    (p : MvPolynomial I ℂ) :
    (∫⁻ x, positiveLogNorm (MvPolynomial.eval x p) ∂Measure.pi (fun _ : I ↦ μ))<⊤ := by
  let ν := Measure.pi (fun _ : I ↦ μ)
  let F (q : MvPolynomial I ℂ) (x : I → ℂ) := positiveLogNorm (MvPolynomial.eval x q)
  have hF (q : MvPolynomial I ℂ) : Measurable (F q) :=
    measurable_positiveLogNorm.comp q.continuous_eval.measurable
  change (∫⁻ x, F p x ∂ν)<⊤
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [F,MvPolynomial.eval_C,lintegral_const,measure_univ,mul_one,positiveLogNorm]
    exact ENNReal.ofReal_lt_top
  | add p q hp hq =>
    have h (x : I → ℂ) : F (p+q) x≤ENNReal.ofReal (Real.log 2)+F p x+F q x := by
      simp only [F,map_add]
      exact positiveLogNorm_add_le _ _
    refine lt_of_le_of_lt (lintegral_mono h) ?_
    have hs : Measurable (fun x ↦ ENNReal.ofReal (Real.log 2)+F p x) := (hF p).const_add _
    rw [lintegral_add_left hs,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hp⟩,hq⟩
  | mul_X p i hp =>
    have h (x : I → ℂ) : F (p*MvPolynomial.X i) x≤F p x+positiveLogNorm (x i) := by
      simp only [F,map_mul,MvPolynomial.eval_X]
      exact positiveLogNorm_mul_le _ _
    refine lt_of_le_of_lt (lintegral_mono h) ?_
    rw [lintegral_add_left (hF p)]
    have hI : (∫⁻ x, positiveLogNorm (x i) ∂ν)<⊤ :=
      (measurePreserving_eval (μ := fun _ : I ↦ μ) i).lintegral_comp measurable_positiveLogNorm ▸ hμ
    exact ENNReal.add_lt_top.mpr ⟨hp,hI⟩

end NHBandPoisson
