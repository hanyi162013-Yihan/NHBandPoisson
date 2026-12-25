module

public import PeriodicBands.ChronologicalLastRows
public import PeriodicBands.InitialPhysicalMinors
public import PeriodicBands.OriginalRowArrayLaw

/-! # Last-row scalar tests with the concrete initial and noise events

The initial support failure and full noise failure are paid once each.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem WeightedComplexPatternConcentration.concrete_last_rows_failure
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {w q : ℕ} (hw : 0 < w) (hq : q ≤ w) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, ell ≤ θ n j)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ∃ i : Fin q,
        ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m))
          (finalChronologicalIndex w q i)
          (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x)‖ <
            c * pastNormalThreshold δ L D / Real.sqrt w} ≤
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        (finiteHistoryPrefix (Nat.sub_le w q) ⁻¹' InitialPhysicalMinorFailure δ θ (matrixRowSequence D) (w - q)) +
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | L * w < ∑ i, ∑ j, ‖physicalPastNoise w θ x i j‖ ^ 2} +
      (q : ℝ) * C / Real.sqrt (sparseMinorDimension w) := by
  classical
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)
  let Good := fun i : Fin q => GoodPhysicalPast δ L θ D (finalChronologicalIndex w q i)
  let I : Set (Fin w → Fin w → ℝ) :=
    finiteHistoryPrefix (Nat.sub_le w q) ⁻¹' InitialPhysicalMinorFailure δ θ (matrixRowSequence D) (w - q)
  let N : Set (Fin w → Fin w → ℝ) := {x | L * w < ∑ i, ∑ j, ‖physicalPastNoise w θ x i j‖ ^ 2}
  let J : Set (Fin w → Fin w → ℝ) := {x | ∃ i : Fin q,
    finitePrefix (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x) ∈ Good i ∧
    ‖chronologicalRowResidual row (finalChronologicalIndex w q i)
      (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x)‖ <
        c * pastNormalThreshold δ L D / Real.sqrt w}
  have hJ : ν.real J ≤ (q : ℝ) * C / Real.sqrt (sparseMinorDimension w) :=
    hSmall.last_rows_failure_on_past_events hC hw (sparseMinorDimension_bounds hw).1 hq
      (pastNormalThreshold_pos δ L D) tags θ hθ (matrixRowSequence D) Good
      (fun i => goodPhysicalPast_measurableSet δ L θ D _) (fun i x hx =>
        goodPhysicalPast_large_normal hw (finalChronologicalIndex_lt hq i) hδ hL θ D x hx)
  have hSub : {x | ∃ i : Fin q, ‖chronologicalRowResidual row (finalChronologicalIndex w q i)
      (finiteHistoryPrefix (Nat.succ_le_of_lt (finalChronologicalIndex_lt hq i)) x)‖ <
        c * pastNormalThreshold δ L D / Real.sqrt w} ⊆ (I ∪ N) ∪ J := by
    rintro x ⟨i, hi⟩
    by_cases hI : x ∈ I
    · exact Or.inl (Or.inl hI)
    by_cases hN : x ∈ N
    · exact Or.inl (Or.inr hN)
    apply Or.inr
    refine ⟨i, ?_, hi⟩
    rw [finitePrefix_finiteHistoryPrefix]
    have hmn : w - q ≤ finalChronologicalIndex w q i := by dsimp [finalChronologicalIndex]; omega
    have hn : finalChronologicalIndex w q i ≤ w := (finalChronologicalIndex_lt hq i).le
    apply initial_minors_and_full_energy_give_good_past hw hmn hn δ L θ D x
    · intro s
      by_contra hMinor
      apply hI
      change ∃ s : ColumnSupport w (sparseMinorDimension w), _
      refine ⟨s, ?_⟩
      simpa only [finiteHistoryPrefix] using hMinor
    · exact le_of_not_gt hN
  change ν.real _ ≤ ν.real I + ν.real N + _
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hJ))

end PeriodicBands
