module

public import PeriodicBands.NearZeroLoss
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Real logarithmic cutoff estimates, with the extended loss retained

Real negativeLog is used for Bochner estimates only. Its agreement with the
extended nearZeroLoss is asserted for nonzero arguments; the extended square
moment will separately exclude zero singular values almost everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def negativeLog (x : ℝ) : ℝ := max 0 (-Real.log x)

def truncatedNegativeLog (δ x : ℝ) : ℝ := if x < δ then negativeLog x else 0

theorem negativeLog_nonneg (x : ℝ) : 0 ≤ negativeLog x := le_max_left _ _

theorem negativeLog_measurable : Measurable negativeLog := measurable_const.max Real.measurable_log.neg

theorem truncatedNegativeLog_measurable (δ : ℝ) : Measurable (truncatedNegativeLog δ) :=
  negativeLog_measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const

theorem truncatedNegativeLog_nonneg (δ x : ℝ) : 0 ≤ truncatedNegativeLog δ x := by
  unfold truncatedNegativeLog
  split_ifs
  · exact negativeLog_nonneg x
  · exact le_rfl

theorem truncatedNegativeLog_le (δ x : ℝ) : truncatedNegativeLog δ x ≤ negativeLog x := by
  unfold truncatedNegativeLog
  split_ifs
  · exact le_rfl
  · exact negativeLog_nonneg x

theorem negativeLog_ofReal_eq_loss {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (negativeLog x) = nearZeroLoss x := by
  simp only [nearZeroLoss, hx.ne', if_false, abs_of_pos hx, negativeLog,
    ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_eq_right bot_le

theorem negativeLog_le_of_lower {x b U : ℝ} (hb : 0 < b) (hbx : b ≤ x)
    (hU : 0 ≤ U) (hLog : -Real.log b ≤ U) : negativeLog x ≤ U := by
  apply max_le hU
  linarith [Real.log_le_log hb hbx]

theorem truncatedNegativeLog_exp_le_square {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    truncatedNegativeLog (Real.exp (-T)) x ≤ negativeLog x ^ 2 / T := by
  unfold truncatedNegativeLog
  split_ifs with hCut
  · have hLog := Real.log_lt_log hx hCut
    rw [Real.log_exp] at hLog
    have hLoss : T ≤ negativeLog x := by
      exact (by linarith : T ≤ -Real.log x).trans (le_max_right _ _)
    apply (le_div_iff₀ hT).mpr
    nlinarith [negativeLog_nonneg x]
  · exact div_nonneg (sq_nonneg _) hT.le

end PeriodicBands
