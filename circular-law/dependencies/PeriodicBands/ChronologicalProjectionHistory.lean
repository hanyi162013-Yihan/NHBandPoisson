module

public import PeriodicBands.ChronologicalProjectionUpdate
public import PeriodicBands.GreedyProjectionHistory

/-! # A Borel chronological projection fixing all previously revealed rows

Exactly dependent rows leave the projection unchanged. No rank or
nondegeneracy hypothesis is imposed on a history.
-/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def chronologicalProjection {Ω : Type*} {w : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) :
    (n : ℕ) → (Fin n → Ω) → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)
  | 0, _ => 0
  | n + 1, x => greedyProjectionUpdate
      (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n)))

def chronologicalRowResidual {Ω : Type*} {w : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin w))
    (n : ℕ) (x : Fin (n + 1) → Ω) : EuclideanSpace ℂ (Fin w) :=
  greedyProjectionResidual (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n)))

theorem chronologicalProjection_is_projection {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) :
    IsStarProjection (chronologicalProjection row n x) := by
  induction n with
  | zero => exact IsStarProjection.zero _
  | succ n ih => exact chronological_projection_update_is_projection _ (ih _) _

theorem chronologicalProjection_fixes_past_row {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) (i : Fin n) :
    chronologicalProjection row n x (row i.val (x i)) = row i.val (x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | cast i =>
      exact greedyProjectionUpdate_preserves_fixed _
        (chronologicalProjection_is_projection row n (finitePrefix x)) _ _ (ih (finitePrefix x) i)
    | last =>
      exact chronological_projection_update_fixes_row _
        (chronologicalProjection_is_projection row n (finitePrefix x)) _

theorem chronologicalProjection_finrank_le_history {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) :
    Module.finrank ℂ (chronologicalProjection row n x).range ≤ n := by
  induction n with
  | zero => simp [chronologicalProjection]
  | succ n ih =>
    apply (chronological_projection_update_finrank_le _
      (chronologicalProjection_is_projection row n (finitePrefix x)) _).trans
    exact Nat.add_le_add_right (ih (finitePrefix x)) 1

theorem chronologicalProjection_complement_finrank_ge {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) :
    w - n ≤ Module.finrank ℂ (1 - chronologicalProjection row n x).range := by
  rw [starProjection_complement_finrank _ (chronologicalProjection_is_projection row n x), finrank_euclideanSpace_fin]
  exact Nat.sub_le_sub_left (chronologicalProjection_finrank_le_history row n x) w

theorem chronologicalProjection_measurable {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (hRow : ∀ n, Measurable (row n)) (n : ℕ) :
    Measurable (chronologicalProjection row n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x : Fin (n + 1) → Ω => greedyProjectionUpdate
      (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n))))
    have hPair : Measurable (fun x : Fin (n + 1) → Ω =>
        (chronologicalProjection row n (finitePrefix x), row n (x (Fin.last n)))) :=
      (ih.comp (finitePrefix_measurable n)).prodMk ((hRow n).comp (measurable_pi_apply _))
    have h := (greedyProjectionUpdate_measurable w).comp hPair
    exact h

theorem chronologicalRowResidual_measurable {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (hRow : ∀ n, Measurable (row n)) (n : ℕ) :
    Measurable (chronologicalRowResidual row n) := by
  have hPair : Measurable (fun x : Fin (n + 1) → Ω =>
      (chronologicalProjection row n (finitePrefix x), row n (x (Fin.last n)))) :=
    ((chronologicalProjection_measurable row hRow n).comp (finitePrefix_measurable n)).prodMk
      ((hRow n).comp (measurable_pi_apply _))
  have h := (greedyProjectionResidual_continuous w).measurable.comp hPair
  exact h

end PeriodicBands
