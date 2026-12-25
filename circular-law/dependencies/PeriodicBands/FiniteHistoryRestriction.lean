module

public import PeriodicBands.OriginalCoordinateSelection
public import PeriodicBands.FinitePrefixSampling

/-! # Restricting the actual full row law to a chronological prefix -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def finiteHistoryPrefix {Ω : Type*} {n N : ℕ} (h : n ≤ N) (x : Fin N → Ω) : Fin n → Ω :=
  fun i => x (i.castLE h)

theorem finiteHistoryPrefix_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)] {n N : ℕ} (h : n ≤ N) :
    MeasurePreserving (finiteHistoryPrefix h) (Measure.pi (fun i : Fin N => μ i.val))
      (Measure.pi (fun i : Fin n => μ i.val)) := by
  have hMP := independent_coordinate_restriction_measurePreserving
    (fun i : Fin N => μ i.val) (fun i : Fin n => i.castLE h) (Fin.castLE_injective h)
  exact hMP

theorem finiteHistoryPrefix_measurable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} (h : n ≤ N) :
    Measurable (finiteHistoryPrefix (Ω := Ω) h) := Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem finitePrefix_finiteHistoryPrefix {Ω : Type*} {n N : ℕ} (h : n + 1 ≤ N) (x : Fin N → Ω) :
    finitePrefix (finiteHistoryPrefix h x) = finiteHistoryPrefix (Nat.le_trans (Nat.le_succ n) h) x := by
  funext i
  rfl

end PeriodicBands
