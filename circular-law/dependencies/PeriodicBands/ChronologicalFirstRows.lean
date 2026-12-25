module

public import PeriodicBands.FullArrayChronologicalRow
public import PeriodicBands.ChronologicalExponentialSum

/-! # Simultaneous original-law control of the first w-q chronological tests -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem OriginalOrthogonalRowBound.first_rows_failure_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) (ha : 0 < a) {w : ℕ} (hw : 0 < w)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, θ n j ∈ Set.Icc ell L)
    (D : ℕ → Fin w → ℂ) {q : ℕ} (hq : q ≤ w) :
    (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ∃ n : Fin (w - q),
        ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n.val
          (finiteHistoryPrefix (Nat.le_trans (Nat.succ_le_of_lt n.isLt) (Nat.sub_le w q)) x)‖ <
            a * Real.sqrt (((w - n.val : ℕ) : ℝ) / w)} ≤
      (3 / (1 - Real.exp (-a))) * Real.exp (-a * q) := by
  classical
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let E : Fin (w - q) → Set (Fin w → Fin w → ℝ) := fun n =>
    {x | ‖chronologicalRowResidual row n.val
      (finiteHistoryPrefix (Nat.le_trans (Nat.succ_le_of_lt n.isLt) (Nat.sub_le w q)) x)‖ <
        a * Real.sqrt (((w - n.val : ℕ) : ℝ) / w)}
  have hEach (n : Fin (w - q)) := hSmall.full_array_chronological_row_probability hw tags θ hθ D
    (Nat.le_trans (Nat.succ_le_of_lt n.isLt) (Nat.sub_le w q))
  change ν.real {x | ∃ n, x ∈ E n} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun n _ => hEach n)).trans
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (chronological_exponential_sum_bound ha hq) (by norm_num : (0 : ℝ) ≤ 3)
  convert h using 1 <;> ring

end PeriodicBands
