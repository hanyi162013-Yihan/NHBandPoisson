module

public import PeriodicBands.NegativeLogCutoff

/-! # Removing regularization uses only the negative singular-log tail

Above a fixed singular cutoff, the logarithmic regularization cost is uniformly
quadratic in the height. Below the cutoff it is paid by twice the negative log.
A separate positive singular-log tail estimate is unnecessary for this step.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def singularRegularizationGap (s η : ℝ) : ℝ := Real.log (s ^ 2 + η ^ 2) / 2 - Real.log s

theorem singularRegularizationGap_eq_log {s : ℝ} (hs : 0 < s) (η : ℝ) :
    singularRegularizationGap s η = Real.log (1 + (η / s) ^ 2) / 2 := by
  have hOne : 0 < 1 + (η / s) ^ 2 := by positivity
  have he : s ^ 2 + η ^ 2 = s ^ 2 * (1 + (η / s) ^ 2) := by field_simp <;> ring
  rw [singularRegularizationGap, he, Real.log_mul (pow_ne_zero 2 hs.ne') hOne.ne', Real.log_pow]
  ring

theorem singularRegularizationGap_nonneg {s : ℝ} (hs : 0 < s) (η : ℝ) :
    0 ≤ singularRegularizationGap s η := by
  rw [singularRegularizationGap_eq_log hs]
  exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (η / s)])) (by norm_num)

theorem singularRegularizationGap_above_cutoff {s δ : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s) (η : ℝ) :
    singularRegularizationGap s η ≤ η ^ 2 / (2 * δ ^ 2) := by
  have hs : 0 < s := hδ.trans_le hδs
  rw [singularRegularizationGap_eq_log hs]
  have hLog : Real.log (1 + (η / s) ^ 2) ≤ (η / s) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (η / s) ^ 2)]
  have hRatio : (η / s) ^ 2 ≤ η ^ 2 / δ ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hδs 2)
  calc
    _ ≤ (η ^ 2 / δ ^ 2) / 2 := div_le_div_of_nonneg_right (hLog.trans hRatio) (by norm_num)
    _ = _ := by ring

theorem singularRegularizationGap_below_cutoff {s δ η : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1)
    (hCut : δ ≤ Real.exp (-1)) (hsδ : s < δ) :
    singularRegularizationGap s η ≤ 2 * negativeLog s := by
  have hsExp : s < Real.exp (-1) := hsδ.trans_le hCut
  have hExp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hs1 : s ≤ 1 := hsExp.le.trans hExp1
  have hLog := Real.log_lt_log hs hsExp
  rw [Real.log_exp] at hLog
  have hNeg : negativeLog s = -Real.log s := max_eq_right (by linarith)
  have hRegLog : Real.log (s ^ 2 + η ^ 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < s ^ 2 + η ^ 2)
    nlinarith [sq_nonneg (s - 1), sq_nonneg (η - 1)]
  rw [hNeg]
  unfold singularRegularizationGap
  linarith

theorem singularRegularizationGap_tail_bound {s δ η : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    singularRegularizationGap s η ≤ 2 * truncatedNegativeLog δ s + η ^ 2 / (2 * δ ^ 2) := by
  by_cases hsδ : s < δ
  · rw [truncatedNegativeLog, if_pos hsδ]
    exact (singularRegularizationGap_below_cutoff hs hη hη1 hCut hsδ).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [truncatedNegativeLog, if_neg hsδ, mul_zero, zero_add]
    exact singularRegularizationGap_above_cutoff hδ (le_of_not_gt hsδ) η

theorem finite_regularization_gap_tail_bound {M : ℕ} (hM : 0 < M)
    (s : Fin M → ℝ) (hs : ∀ i, 0 < s i) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    (∑ i, singularRegularizationGap (s i) η) / M ≤
      2 * ((∑ i, truncatedNegativeLog δ (s i)) / M) + η ^ 2 / (2 * δ ^ 2) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h : (∑ i, singularRegularizationGap (s i) η) ≤
      ∑ i, (2 * truncatedNegativeLog δ (s i) + η ^ 2 / (2 * δ ^ 2)) :=
    Finset.sum_le_sum (fun i _ => singularRegularizationGap_tail_bound (hs i) hδ hη hη1 hCut)
  have hd := div_le_div_of_nonneg_right h hMR.le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  convert! hd using 1 <;> field_simp <;> ring

end PeriodicBands
