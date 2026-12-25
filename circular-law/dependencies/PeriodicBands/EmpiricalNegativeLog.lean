module

public import PeriodicBands.NegativeLogCutoff
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Empirical negative logarithms and their small-value tails -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def empiricalNegativeLog (M : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, negativeLog (s j)) / M

def empiricalNegativeLogTail (M : ℕ) (δ : ℝ) (s : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, truncatedNegativeLog δ (s j)) / M

def empiricalNegativeLogSquare (M : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, negativeLog (s j) ^ 2) / M

theorem empiricalNegativeLog_nonneg (M : ℕ) (s : ℕ → ℝ) : 0 ≤ empiricalNegativeLog M s := by
  exact div_nonneg (Finset.sum_nonneg (fun j _ => negativeLog_nonneg _)) (Nat.cast_nonneg M)

theorem empiricalNegativeLogTail_nonneg (M : ℕ) (δ : ℝ) (s : ℕ → ℝ) :
    0 ≤ empiricalNegativeLogTail M δ s := by
  exact div_nonneg (Finset.sum_nonneg (fun j _ => truncatedNegativeLog_nonneg δ _)) (Nat.cast_nonneg M)

theorem empiricalNegativeLogTail_le (M : ℕ) (δ : ℝ) (s : ℕ → ℝ) :
    empiricalNegativeLogTail M δ s ≤ empiricalNegativeLog M s := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact Finset.sum_le_sum (fun j _ => truncatedNegativeLog_le δ _)

theorem truncatedNegativeLog_mono_cutoff {δ ε x : ℝ} (hδε : δ ≤ ε) :
    truncatedNegativeLog δ x ≤ truncatedNegativeLog ε x := by
  unfold truncatedNegativeLog
  split_ifs with hx hε hε
  · exact le_rfl
  · exact False.elim (hε (hx.trans_le hδε))
  · exact negativeLog_nonneg x
  · exact le_rfl

theorem empiricalNegativeLogTail_mono_cutoff (M : ℕ) (s : ℕ → ℝ)
    {δ ε : ℝ} (hδε : δ ≤ ε) :
    empiricalNegativeLogTail M δ s ≤ empiricalNegativeLogTail M ε s := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact Finset.sum_le_sum (fun j _ => truncatedNegativeLog_mono_cutoff hδε)

theorem empiricalNegativeLogTail_exp_square_bound {M : ℕ} {T : ℝ} (hT : 0 < T)
    (s : ℕ → ℝ) (hs : ∀ j < M, 0 < s j) :
    T * empiricalNegativeLogTail M (Real.exp (-T)) s ≤ empiricalNegativeLogSquare M s := by
  unfold empiricalNegativeLogTail empiricalNegativeLogSquare
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  apply Finset.sum_le_sum
  intro j hj
  have h := truncatedNegativeLog_exp_le_square hT (hs j (Finset.mem_range.mp hj))
  have h' := (le_div_iff₀ hT).mp h
  simpa only [mul_comm] using h'

theorem empiricalNegativeLog_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ) (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j)) :
    Measurable (fun x => empiricalNegativeLog M (s x)) := by
  unfold empiricalNegativeLog
  exact (Finset.measurable_sum _ (fun j hj => negativeLog_measurable.comp (hs j (Finset.mem_range.mp hj)))).div_const _

theorem empiricalNegativeLogTail_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ) (δ : ℝ) (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j)) :
    Measurable (fun x => empiricalNegativeLogTail M δ (s x)) := by
  unfold empiricalNegativeLogTail
  exact (Finset.measurable_sum _ (fun j hj => (truncatedNegativeLog_measurable δ).comp (hs j (Finset.mem_range.mp hj)))).div_const _

end PeriodicBands
