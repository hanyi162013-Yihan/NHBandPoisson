module

public import PeriodicBands.ChronologicalScalarRow

/-! # Simultaneous scalar tests for the final q rows on good past events -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def finalChronologicalIndex (w q : ℕ) (i : Fin q) : ℕ := w - q + i.val

theorem finalChronologicalIndex_lt {w q : ℕ} (hq : q ≤ w) (i : Fin q) : finalChronologicalIndex w q i < w := by
  have hi := i.isLt
  dsimp only [finalChronologicalIndex]
  omega

theorem WeightedComplexPatternConcentration.last_rows_failure_on_past_events
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {w k q : ℕ} (hw : 0 < w) (hk : 0 < k) (hq : q ≤ w) {β : ℝ} (hβ : 0 < β)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j)
    (D : ℕ → Fin w → ℂ)
    (Good : (i : Fin q) → Set (Fin (finalChronologicalIndex w q i) → (Fin w → ℝ)))
    (hGood : ∀ i, MeasurableSet (Good i))
    (hNormal : ∀ i, ∀ x ∈ Good i, LargeCoordinateNormal
      (1 - chronologicalProjection (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m))
        (finalChronologicalIndex w q i) x) β k) :
    (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ∃ i : Fin q,
        finitePrefix (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x) ∈ Good i ∧
        ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m))
          (finalChronologicalIndex w q i)
          (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x)‖ <
            c * β / Real.sqrt w} ≤ (q : ℝ) * C / Real.sqrt k := by
  classical
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let E : Fin q → Set (Fin w → Fin w → ℝ) := fun i =>
    {x | finitePrefix (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x) ∈ Good i ∧
      ‖chronologicalRowResidual row (finalChronologicalIndex w q i)
        (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x)‖ < c * β / Real.sqrt w}
  have hEach (i : Fin q) : ν.real (E i) ≤ C / Real.sqrt k :=
    hSmall.full_array_scalar_row_probability hC hw hk hβ tags θ hθ D
      (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) (Good i) (hGood i) (hNormal i)
  change ν.real {x | ∃ i, x ∈ E i} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hEach i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc] using h

end PeriodicBands
