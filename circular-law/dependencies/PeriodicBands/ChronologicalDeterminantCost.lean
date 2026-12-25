module

public import PeriodicBands.FullChronologicalResidual
public import PeriodicBands.PastHistoryLargeNormal

/-! # The final numerical determinant cost is C q (w+V(D)) -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem chronological_numerical_cost {w q : ℕ} (hw : 0 < w) (hq : 0 < q)
    {a c S K : ℝ} (ha : 0 < a) (hc : 0 < c) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    -(|Real.log a| + |Real.log c| + K + 2) * q * ((w : ℝ) + S) ≤
      (w : ℝ) * Real.log a - w / 2 +
        (q : ℝ) * Real.log (c * Real.exp (-2 * S - K * w) / Real.sqrt w) := by
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqNonneg : (0 : ℝ) ≤ q := by positivity
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  have hLog : Real.log (c * Real.exp (-2 * S - K * w) / Real.sqrt w) =
      Real.log c - 2 * S - K * w - Real.log w / 2 := by
    rw [Real.log_div (mul_pos hc (Real.exp_pos _)).ne' hRoot.ne',
      Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hwPos.le]
    ring
  have hFirst : -((|Real.log a| + 1 / 2) * w) ≤ (w : ℝ) * Real.log a - w / 2 := by
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log a)) hwPos.le
    nlinarith
  have hCScaled : |Real.log c| ≤ |Real.log c| * (w : ℝ) :=
    le_mul_of_one_le_right (abs_nonneg _) hwOne
  have hLogW : Real.log (w : ℝ) ≤ w := le_trans (Real.log_le_sub_one_of_pos hwPos) (by linarith)
  have hLast : -((|Real.log c| + K + 1 / 2) * w + 2 * S) ≤
      Real.log (c * Real.exp (-2 * S - K * w) / Real.sqrt w) := by
    rw [hLog]
    nlinarith [neg_abs_le (Real.log c)]
  have hAbsorb : -(q : ℝ) * ((|Real.log a| + 1 / 2) * w) ≤
      -((|Real.log a| + 1 / 2) * w) := by
    have hNonneg : 0 ≤ (|Real.log a| + 1 / 2) * (w : ℝ) := by positivity
    have h := le_mul_of_one_le_left hNonneg hqOne
    nlinarith
  have hBudget : ((|Real.log a| + 1 / 2) + (|Real.log c| + K + 1 / 2)) * w + 2 * S ≤
      (|Real.log a| + |Real.log c| + K + 2) * ((w : ℝ) + S) := by
    have hNonneg : 0 ≤ (|Real.log a| + |Real.log c| + K) * S := mul_nonneg (by positivity) hS
    nlinarith
  have hBudgetQ := mul_le_mul_of_nonneg_left hBudget hqNonneg
  have hLastQ := mul_le_mul_of_nonneg_left hLast hqNonneg
  nlinarith

def chronologicalDeterminantCost (a c δ L : ℝ) : ℝ :=
  |Real.log a| + |Real.log c| + |Real.log δ| + 11 + 3 * L / 2 + Real.log 2

theorem chronologicalDeterminantCost_pos (a c δ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 < chronologicalDeterminantCost a c δ L := by
  have hLog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold chronologicalDeterminantCost
  positivity

theorem chronological_tests_give_determinant_cutoff {Ω : Type*} {w q : ℕ}
    (hw : 0 < w) (hq : 0 < q) (hqw : q ≤ w) {a c δ L : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) (hL : 0 ≤ L)
    (D : Matrix (Fin w) (Fin w) ℂ) (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω)
    (hTests : ∀ i, chronologicalTestScale q a (c * pastNormalThreshold δ L D / Real.sqrt w) i ≤
      fullChronologicalResidual row x i) :
    -chronologicalDeterminantCost a c δ L * q * ((w : ℝ) + graphLogVolume D) ≤
      Real.log ‖Matrix.det (fun i j : Fin w => row i.val (x i) j)‖ := by
  have hPositive : 0 < c * pastNormalThreshold δ L D / Real.sqrt w :=
    div_pos (mul_pos hc (pastNormalThreshold_pos δ L D)) (Real.sqrt_pos.mpr (by exact_mod_cast hw))
  have hLog := full_chronological_tests_log_det hw hqw ha ha1 hPositive row x hTests
  have hK : 0 ≤ |Real.log δ| + 9 + 3 * L / 2 + Real.log 2 := by
    have hLog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hCost := chronological_numerical_cost hw hq ha hc (graphLogVolume_nonneg D) hK
  apply le_trans _ hLog
  convert hCost using 1 <;> simp only [chronologicalDeterminantCost, pastNormalThreshold] <;> ring

theorem chronological_tests_give_positive_determinant_cutoff {Ω : Type*} {w q : ℕ}
    (hw : 0 < w) (hq : 0 < q) (hqw : q ≤ w) {a c δ L : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) (hL : 0 ≤ L)
    (D : Matrix (Fin w) (Fin w) ℂ) (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω)
    (hTests : ∀ i, chronologicalTestScale q a (c * pastNormalThreshold δ L D / Real.sqrt w) i ≤
      fullChronologicalResidual row x i) :
    Real.exp (-chronologicalDeterminantCost a c δ L * q * ((w : ℝ) + graphLogVolume D)) ≤
      ‖Matrix.det (fun i j : Fin w => row i.val (x i) j)‖ := by
  have hb : 0 < c * pastNormalThreshold δ L D / Real.sqrt w :=
    div_pos (mul_pos hc (pastNormalThreshold_pos δ L D)) (Real.sqrt_pos.mpr (by exact_mod_cast hw))
  have hPos := full_chronological_tests_det_pos hw ha hb row x hTests
  have h := Real.exp_le_exp.mpr
    (chronological_tests_give_determinant_cutoff hw hq hqw ha ha1 hc hL D row x hTests)
  rwa [Real.exp_log hPos] at h

end PeriodicBands
