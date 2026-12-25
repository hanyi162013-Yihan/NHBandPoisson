module

public import PeriodicBands.ChronologicalLogCost
public import Mathlib.Algebra.BigOperators.Field

/-! # The total logarithmic cost of all chronological square-root scales -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem chronological_reverse_logarithmic_cost (w : ℕ) :
    (∑ i : Fin w, Real.log ((w : ℝ) / ((w - i.val : ℕ) : ℝ))) ≤ w := by
  have hReverse (i : Fin w) : ((w - i.val : ℕ) : ℝ) = ((Fin.rev i).val : ℝ) + 1 := by
    have hNat : w - i.val = (Fin.rev i).val + 1 := by rw [Fin.val_rev]; omega
    exact_mod_cast hNat
  calc
    _ = ∑ i : Fin w, Real.log ((w : ℝ) / (((Fin.rev i).val : ℝ) + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hReverse]
    _ = ∑ i : Fin w, Real.log ((w : ℝ) / ((i.val : ℝ) + 1)) :=
      Equiv.sum_comp (Fin.revPerm (n := w)) (fun i : Fin w => Real.log ((w : ℝ) / ((i.val : ℝ) + 1)))
    _ ≤ w := chronological_logarithmic_cost_bound w

theorem chronological_ratio_log_sum_lower {w : ℕ} (hw : 0 < w) :
    -(w : ℝ) ≤ ∑ i : Fin w, Real.log (((w - i.val : ℕ) : ℝ) / w) := by
  have hW : (0 : ℝ) < w := by exact_mod_cast hw
  have hEach (i : Fin w) : Real.log (((w - i.val : ℕ) : ℝ) / w) =
      -Real.log ((w : ℝ) / ((w - i.val : ℕ) : ℝ)) := by
    have hi : (0 : ℝ) < (w - i.val : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
    rw [Real.log_div hi.ne' hW.ne', Real.log_div hW.ne' hi.ne']
    ring
  simp_rw [hEach]
  rw [Finset.sum_neg_distrib]
  linarith [chronological_reverse_logarithmic_cost w]

def chronologicalBaseScale {w : ℕ} (a : ℝ) (i : Fin w) : ℝ :=
  a * Real.sqrt (((w - i.val : ℕ) : ℝ) / w)

theorem chronologicalBaseScale_pos {w : ℕ} (hw : 0 < w) {a : ℝ} (ha : 0 < a) (i : Fin w) :
    0 < chronologicalBaseScale a i := by
  apply mul_pos ha
  apply Real.sqrt_pos.mpr
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) (by exact_mod_cast hw)

theorem chronologicalBaseScale_le_one {w : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (i : Fin w) :
    chronologicalBaseScale a i ≤ 1 := by
  have hRoot : Real.sqrt (((w - i.val : ℕ) : ℝ) / w) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg w)
    exact_mod_cast Nat.sub_le w i.val
  exact (mul_le_mul_of_nonneg_left hRoot ha).trans (by simpa using ha1)

theorem chronological_base_log_sum_lower {w : ℕ} (hw : 0 < w) {a : ℝ} (ha : 0 < a) :
    (w : ℝ) * Real.log a - w / 2 ≤ ∑ i : Fin w, Real.log (chronologicalBaseScale a i) := by
  have hEach (i : Fin w) : Real.log (chronologicalBaseScale a i) =
      Real.log a + Real.log (((w - i.val : ℕ) : ℝ) / w) / 2 := by
    have hi : (0 : ℝ) < ((w - i.val : ℕ) : ℝ) / w :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) (by exact_mod_cast hw)
    exact (Real.log_mul ha.ne' (Real.sqrt_pos.mpr hi).ne').trans (by rw [Real.log_sqrt hi.le])
  simp_rw [hEach]
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [chronological_ratio_log_sum_lower hw]

end PeriodicBands
