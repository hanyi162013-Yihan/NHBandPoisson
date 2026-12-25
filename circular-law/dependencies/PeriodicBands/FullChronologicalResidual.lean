module

public import PeriodicBands.ChronologicalDeterminantIdentity
public import PeriodicBands.ChronologicalProductCost

/-! # Chronological residuals indexed by the actual full matrix rows -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def fullChronologicalResidual {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω) (i : Fin w) : ℝ :=
  ‖chronologicalRowResidual row i.val (finiteHistoryPrefix (Nat.succ_le_of_lt i.isLt) x)‖

def chronologicalTestScale {w : ℕ} (q : ℕ) (a b : ℝ) (i : Fin w) : ℝ :=
  if i.val < w - q then chronologicalBaseScale a i else b

theorem full_chronological_tests_det_pos {Ω : Type*} {w q : ℕ}
    (hw : 0 < w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω)
    (hTests : ∀ i, chronologicalTestScale q a b i ≤ fullChronologicalResidual row x i) :
    0 < ‖Matrix.det (fun i j : Fin w => row i.val (x i) j)‖ := by
  have hTests' : ∀ i, if i.val < w - q then chronologicalBaseScale a i ≤ fullChronologicalResidual row x i
      else b ≤ fullChronologicalResidual row x i := by
    intro i
    have h := hTests i
    unfold chronologicalTestScale at h
    split_ifs at h ⊢ with hi <;> exact h
  have hPos := chronological_test_positive hw ha hb (fullChronologicalResidual row x) hTests'
  rw [chronological_row_determinant_norm row x hPos]
  exact Finset.prod_pos (fun i _ => hPos i)

theorem full_chronological_tests_log_det {Ω : Type*} {w q : ℕ}
    (hw : 0 < w) (hq : q ≤ w) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω)
    (hTests : ∀ i, chronologicalTestScale q a b i ≤ fullChronologicalResidual row x i) :
    (w : ℝ) * Real.log a - w / 2 + (q : ℝ) * Real.log b ≤
      Real.log ‖Matrix.det (fun i j : Fin w => row i.val (x i) j)‖ := by
  have hTests' : ∀ i, if i.val < w - q then chronologicalBaseScale a i ≤ fullChronologicalResidual row x i
      else b ≤ fullChronologicalResidual row x i := by
    intro i
    have h := hTests i
    unfold chronologicalTestScale at h
    split_ifs at h ⊢ with hi <;> exact h
  have hPos := chronological_test_positive hw ha hb (fullChronologicalResidual row x) hTests'
  rw [chronological_row_determinant_norm row x hPos]
  exact chronological_product_log_lower hw hq ha ha1 hb (fullChronologicalResidual row x) hTests'

end PeriodicBands
