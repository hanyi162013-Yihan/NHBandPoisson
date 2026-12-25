module

public import PeriodicBands.ChronologicalProjectionHistory
public import PeriodicBands.BiorthogonalRightInverse

/-! # A Borel projection onto every row except a specified row -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def omittedRowSequence {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (n : ℕ) :
    Ω → EuclideanSpace ℂ (Fin w) :=
  if hn : n < k then row (i.succAbove ⟨n, hn⟩) else fun _ => 0

def omittedRowProjection {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (x : Fin k → Ω) :
    EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w) :=
  chronologicalProjection (omittedRowSequence row i) k x

def fullOmittedRowProjection {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (x : Fin (k + 1) → Ω) :
    EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w) :=
  omittedRowProjection row i (fun j => x (i.succAbove j))

theorem omittedRowProjection_is_projection {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (x : Fin k → Ω) :
    IsStarProjection (omittedRowProjection row i x) := chronologicalProjection_is_projection _ _ _

theorem omittedRowProjection_fixes_other_row {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (x : Fin k → Ω) (j : Fin k) :
    omittedRowProjection row i x (row (i.succAbove j) (x j)) = row (i.succAbove j) (x j) := by
  have h := chronologicalProjection_fixes_past_row (omittedRowSequence row i) k x j
  simpa only [omittedRowSequence, j.isLt, dite_true, omittedRowProjection] using h

theorem fullOmittedRowProjection_fixes_other_row {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i j : Fin (k + 1))
    (hij : i ≠ j) (x : Fin (k + 1) → Ω) :
    fullOmittedRowProjection row i x (row j (x j)) = row j (x j) := by
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  subst j
  exact omittedRowProjection_fixes_other_row row i _ r

theorem omittedRowProjection_complement_finrank {Ω : Type*} {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (i : Fin (k + 1)) (x : Fin k → Ω) :
    w - k ≤ Module.finrank ℂ (1 - omittedRowProjection row i x).range :=
  chronologicalProjection_complement_finrank_ge _ _ _

theorem omittedRowProjection_measurable {Ω : Type*} [MeasurableSpace Ω] {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (hRow : ∀ i, Measurable (row i))
    (i : Fin (k + 1)) : Measurable (omittedRowProjection row i) := by
  apply chronologicalProjection_measurable
  intro n
  by_cases hn : n < k
  · simpa only [omittedRowSequence, hn, dite_true] using hRow (i.succAbove ⟨n, hn⟩)
  · simp only [omittedRowSequence, hn, dite_false]
    exact measurable_const

theorem fullOmittedRowProjection_measurable {Ω : Type*} [MeasurableSpace Ω] {k w : ℕ}
    (row : Fin (k + 1) → Ω → EuclideanSpace ℂ (Fin w)) (hRow : ∀ i, Measurable (row i))
    (i : Fin (k + 1)) : Measurable (fullOmittedRowProjection row i) :=
  (omittedRowProjection_measurable row hRow i).comp (Measurable.of_eval (fun j => measurable_pi_apply _))

end PeriodicBands
