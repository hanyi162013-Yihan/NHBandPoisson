module

public import PeriodicBands.ChronologicalScaleCost

/-! # From successful early and final tests to a logarithmic product bound -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sum_fin_last_constant {w q : ℕ} (hq : q ≤ w) (t : ℝ) :
    (∑ i : Fin w, if i.val < w - q then 0 else t) = (q : ℝ) * t := by
  have hGeneral (m q : ℕ) : (∑ i : Fin (m + q), if i.val < m then 0 else t) = (q : ℝ) * t := by
    rw [Fin.sum_univ_add]
    have hFirst (i : Fin m) : (if (Fin.castAdd q i).val < m then (0 : ℝ) else t) = 0 := by
      simp [i.isLt]
    have hLast (i : Fin q) : (if (Fin.natAdd m i).val < m then (0 : ℝ) else t) = t := by simp
    simp only [hFirst, hLast, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
  have hLift : ∀ w' : ℕ, w' = w - q + q →
      (∑ i : Fin w', if i.val < w - q then 0 else t) = (q : ℝ) * t := by
    intro w' heq
    subst w'
    exact hGeneral (w - q) q
  exact hLift w (Nat.sub_add_cancel hq).symm

theorem chronological_test_positive {w q : ℕ} (hw : 0 < w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (r : Fin w → ℝ) (hTests : ∀ i, if i.val < w - q then chronologicalBaseScale a i ≤ r i else b ≤ r i) :
    ∀ i, 0 < r i := by
  intro i
  have h := hTests i
  split_ifs at h with hi
  · exact lt_of_lt_of_le (chronologicalBaseScale_pos hw ha i) h
  · exact lt_of_lt_of_le hb h

theorem chronological_product_log_lower {w q : ℕ} (hw : 0 < w) (hq : q ≤ w)
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (r : Fin w → ℝ) (hTests : ∀ i, if i.val < w - q then chronologicalBaseScale a i ≤ r i else b ≤ r i) :
    (w : ℝ) * Real.log a - w / 2 + (q : ℝ) * Real.log b ≤ Real.log (∏ i, r i) := by
  classical
  have hPositive := chronological_test_positive hw ha hb r hTests
  have hEach (i : Fin w) : Real.log (chronologicalBaseScale a i) +
      (if i.val < w - q then 0 else Real.log b) ≤ Real.log (r i) := by
    have h := hTests i
    split_ifs at h ⊢ with hi
    · simpa only [add_zero] using Real.log_le_log (chronologicalBaseScale_pos hw ha i) h
    · have hBase : Real.log (chronologicalBaseScale a i) ≤ 0 :=
        Real.log_nonpos (chronologicalBaseScale_pos hw ha i).le (chronologicalBaseScale_le_one ha.le ha1 i)
      have hLog := Real.log_le_log hb h
      linarith
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  rw [Finset.sum_add_distrib, sum_fin_last_constant hq, ← Real.log_prod (fun i _ => (hPositive i).ne')] at hSum
  linarith [chronological_base_log_sum_lower hw ha]

end PeriodicBands
