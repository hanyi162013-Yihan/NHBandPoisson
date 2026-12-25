module

public import PeriodicBands.EmpiricalNegativeLog
public import Mathlib.Basic.ENNReal.BigOperators

/-! # Extended empirical logarithmic losses exclude singular atoms

A finite extended square-log moment implies that every singular value is
positive almost everywhere. The real logarithmic estimates are then equal
to the genuine extended losses, including under the integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def extendedEmpiricalNegativeLog (M : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range M, nearZeroLoss (s j)) / M

def extendedEmpiricalNegativeLogTail (M : ℕ) (δ : ℝ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range M, if s j < δ then nearZeroLoss (s j) else 0) / M

theorem extendedEmpiricalNegativeLog_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ) (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j)) :
    Measurable (fun x => extendedEmpiricalNegativeLog M (s x)) := by
  unfold extendedEmpiricalNegativeLog
  exact (Finset.measurable_sum _ (fun j hj => nearZeroLoss_measurable.comp (hs j (Finset.mem_range.mp hj)))).div_const _

theorem extendedEmpiricalNegativeLogTail_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ) (δ : ℝ) (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j)) :
    Measurable (fun x => extendedEmpiricalNegativeLogTail M δ (s x)) := by
  unfold extendedEmpiricalNegativeLogTail
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j hj
  have hjMeas := hs j (Finset.mem_range.mp hj)
  exact (nearZeroLoss_measurable.comp hjMeas).ite (measurableSet_lt hjMeas measurable_const) measurable_const

theorem extendedEmpiricalNegativeLog_eq_top_of_zero {M j : ℕ} (hj : j < M)
    (s : ℕ → ℝ) (hz : s j = 0) : extendedEmpiricalNegativeLog M s = ⊤ := by
  have hLe : nearZeroLoss (s j) ≤ ∑ k ∈ Finset.range M, nearZeroLoss (s k) :=
    Finset.single_le_sum (f := fun k => nearZeroLoss (s k)) (fun k _ => bot_le) (Finset.mem_range.mpr hj)
  rw [hz, nearZeroLoss_zero] at hLe
  have hSum := top_le_iff.mp hLe
  unfold extendedEmpiricalNegativeLog
  rw [hSum, ENNReal.top_div_of_ne_top (by simp)]

theorem empiricalNegativeLog_ofReal_eq_extended {M : ℕ} (hM : 0 < M)
    (s : ℕ → ℝ) (hs : ∀ j < M, 0 < s j) :
    ENNReal.ofReal (empiricalNegativeLog M s) = extendedEmpiricalNegativeLog M s := by
  unfold empiricalNegativeLog extendedEmpiricalNegativeLog
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => negativeLog_nonneg _)]
  simp only [ENNReal.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => negativeLog_ofReal_eq_loss (hs j (Finset.mem_range.mp hj)))

theorem empiricalNegativeLogTail_ofReal_eq_extended {M : ℕ} (hM : 0 < M) (δ : ℝ)
    (s : ℕ → ℝ) (hs : ∀ j < M, 0 < s j) :
    ENNReal.ofReal (empiricalNegativeLogTail M δ s) = extendedEmpiricalNegativeLogTail M δ s := by
  unfold empiricalNegativeLogTail extendedEmpiricalNegativeLogTail
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => truncatedNegativeLog_nonneg δ _)]
  simp only [ENNReal.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold truncatedNegativeLog
  split_ifs
  · exact negativeLog_ofReal_eq_loss (hs j (Finset.mem_range.mp hj))
  · exact ENNReal.ofReal_zero

theorem finite_extended_square_log_ae_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : ℕ) (s : Ω → ℕ → ℝ)
    (hs : ∀ j < M, Measurable (fun x => s x j))
    (hs0 : ∀ x, ∀ j < M, 0 ≤ s x j)
    (hFinite : (∫⁻ x, extendedEmpiricalNegativeLog M (s x) ^ 2 ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ j < M, 0 < s x j := by
  have hAe := ae_lt_top ((extendedEmpiricalNegativeLog_measurable M s hs).pow_const 2) hFinite
  filter_upwards [hAe] with x hx
  intro j hj
  apply lt_of_le_of_ne (hs0 x j hj)
  intro hz
  have hTop := extendedEmpiricalNegativeLog_eq_top_of_zero hj (s x) hz.symm
  rw [hTop] at hx
  simpa using hx

theorem finite_extended_square_log_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {M : ℕ} (hM : 0 < M) (s : Ω → ℕ → ℝ)
    (hs : ∀ j < M, Measurable (fun x => s x j))
    (hs0 : ∀ x, ∀ j < M, 0 ≤ s x j)
    (hFinite : (∫⁻ x, extendedEmpiricalNegativeLog M (s x) ^ 2 ∂μ) ≠ ⊤) :
    Integrable (fun x => empiricalNegativeLog M (s x) ^ 2) μ ∧
      (∫ x, empiricalNegativeLog M (s x) ^ 2 ∂μ) =
        (∫⁻ x, extendedEmpiricalNegativeLog M (s x) ^ 2 ∂μ).toReal := by
  have hAe := finite_extended_square_log_ae_positive μ M s hs hs0 hFinite
  have hEq : (fun x => (extendedEmpiricalNegativeLog M (s x) ^ 2).toReal) =ᵐ[μ]
      (fun x => empiricalNegativeLog M (s x) ^ 2) := by
    filter_upwards [hAe] with x hx
    rw [← empiricalNegativeLog_ofReal_eq_extended hM (s x) hx,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (empiricalNegativeLog_nonneg M (s x))]
  have hMeas := (extendedEmpiricalNegativeLog_measurable M s hs).pow_const 2
  have hi := integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hFinite
  refine ⟨hi.congr hEq, ?_⟩
  rw [← integral_congr_ae hEq]
  exact integral_toReal hMeas.aemeasurable (ae_lt_top hMeas hFinite)

end PeriodicBands
