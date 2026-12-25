module

public import PeriodicBands.ChronologicalUnitUpdate
public import PeriodicBands.ChronologicalProjectionHistory
public import PeriodicBands.AcceptedRowFrame

/-! # Actual chronological unit residuals and triangular coordinates -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def chronologicalUnitVectors {Ω : Type*} {w : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) :
    (n : ℕ) → (Fin n → Ω) → Fin n → EuclideanSpace ℂ (Fin w)
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.snoc (chronologicalUnitVectors row n (finitePrefix x))
      (greedyProjectionUnitResidual (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n))))

def chronologicalResidualNorms {Ω : Type*} {w : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) :
    (n : ℕ) → (Fin n → Ω) → Fin n → ℝ
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.snoc (chronologicalResidualNorms row n (finitePrefix x))
      ‖greedyProjectionResidual (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n)))‖

def ChronologicalNondegenerate {Ω : Type*} {w : ℕ} (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) :
    (n : ℕ) → (Fin n → Ω) → Prop
  | 0, _ => True
  | n + 1, x => ChronologicalNondegenerate row n (finitePrefix x) ∧
      greedyProjectionResidual (chronologicalProjection row n (finitePrefix x)) (row n (x (Fin.last n))) ≠ 0

theorem chronologicalUnitVectors_fixed {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) (i : Fin n) :
    chronologicalProjection row n x (chronologicalUnitVectors row n x i) = chronologicalUnitVectors row n x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | cast i =>
      simp only [chronologicalProjection, chronologicalUnitVectors, Fin.snoc_castSucc]
      exact greedyProjectionUpdate_preserves_fixed _ (chronologicalProjection_is_projection row n (finitePrefix x))
        _ _ (ih (finitePrefix x) i)
    | last =>
      simp only [chronologicalProjection, chronologicalUnitVectors, Fin.snoc_last]
      exact chronological_projection_update_fixes_unit _ (chronologicalProjection_is_projection row n (finitePrefix x)) _

theorem chronologicalUnitVectors_orthonormal {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω)
    (hGood : ChronologicalNondegenerate row n x) : Orthonormal ℂ (chronologicalUnitVectors row n x) := by
  induction n with
  | zero => exact Orthonormal.of_isEmpty _
  | succ n ih =>
    rw [chronologicalUnitVectors]
    apply orthonormal_snoc_of_orthogonal (ih (finitePrefix x) hGood.1) _
      (greedyProjectionUnitResidual_norm _ _ hGood.2)
    intro i
    exact greedyProjectionUnitResidual_inner_fixed _ (chronologicalProjection_is_projection row n (finitePrefix x))
      _ _ (chronologicalUnitVectors_fixed row n (finitePrefix x) i)

theorem chronologicalUnitVectors_triangular {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω)
    (i j : Fin n) (hij : i < j) : ⟪chronologicalUnitVectors row n x j, row i.val (x i)⟫ = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | cast i =>
      cases j using Fin.lastCases with
      | cast j =>
        simp only [chronologicalUnitVectors, Fin.snoc_castSucc, Fin.val_castSucc]
        exact ih (finitePrefix x) i j (Fin.castSucc_lt_castSucc_iff.mp hij)
      | last =>
        simp only [chronologicalUnitVectors, Fin.snoc_last, Fin.val_castSucc]
        exact greedyProjectionUnitResidual_inner_fixed _ (chronologicalProjection_is_projection row n (finitePrefix x))
          _ _ (chronologicalProjection_fixes_past_row row n (finitePrefix x) i)
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim

theorem chronologicalUnitVectors_diagonal {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) (i : Fin n) :
    ⟪chronologicalUnitVectors row n x i, row i.val (x i)⟫ =
      ((chronologicalResidualNorms row n x i : ℝ) : ℂ) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | cast i =>
      simp only [chronologicalUnitVectors, chronologicalResidualNorms, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih (finitePrefix x) i
    | last =>
      simp only [chronologicalUnitVectors, chronologicalResidualNorms, Fin.snoc_last, Fin.val_last]
      exact chronological_unit_inner_row _ (chronologicalProjection_is_projection row n (finitePrefix x)) _

theorem chronologicalNondegenerate_of_positive_residual_norms {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω)
    (hPositive : ∀ i, 0 < chronologicalResidualNorms row n x i) : ChronologicalNondegenerate row n x := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · apply ih (finitePrefix x)
      intro i
      simpa only [chronologicalResidualNorms, Fin.snoc_castSucc] using hPositive i.castSucc
    · have h := hPositive (Fin.last n)
      simp only [chronologicalResidualNorms, Fin.snoc_last] at h
      exact norm_pos_iff.mp h

end PeriodicBands
