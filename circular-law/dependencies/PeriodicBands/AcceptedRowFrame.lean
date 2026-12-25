module

public import PeriodicBands.GreedyProjectionGeometry
public import Mathlib.Data.Fin.Tuple.Basic

/-! # A quantitative orthonormal certificate for retained rows

The certificate records actual distinct row indices, an orthonormal frame,
triangular row coordinates, and a lower bound for every diagonal entry.
-/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

structure AcceptedRowFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : ℝ) {n : ℕ} (rows : Fin n → E) (Q : E →L[ℂ] E) (r : ℕ) where
  selection : Fin r → Fin n
  selection_injective : Function.Injective selection
  unit : Fin r → E
  orthonormal : Orthonormal ℂ unit
  fixes_unit : ∀ i, Q (unit i) = unit i
  fixes_row : ∀ i, Q (rows (selection i)) = rows (selection i)
  triangular : ∀ i j, i < j → ⟪unit j, rows (selection i)⟫ = 0
  diagonal : ∀ i, τ ≤ ‖⟪unit i, rows (selection i)⟫‖

def AcceptedRowFrame.empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : ℝ) {n : ℕ} (rows : Fin n → E) : AcceptedRowFrame τ rows (0 : E →L[ℂ] E) 0 where
  selection := Fin.elim0
  selection_injective := by intro i; exact i.elim0
  unit := Fin.elim0
  orthonormal := Orthonormal.of_isEmpty _
  fixes_unit := by intro i; exact i.elim0
  fixes_row := by intro i; exact i.elim0
  triangular := by intro i; exact i.elim0
  diagonal := by intro i; exact i.elim0

def AcceptedRowFrame.reindexRows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : ℝ} {n N r : ℕ} {rows : Fin n → E} {Q : E →L[ℂ] E}
    (f : AcceptedRowFrame τ rows Q r) (newRows : Fin N → E) (e : Fin n → Fin N)
    (he : Function.Injective e) (hRows : ∀ i, newRows (e i) = rows i) :
    AcceptedRowFrame τ newRows Q r where
  selection := e ∘ f.selection
  selection_injective := he.comp f.selection_injective
  unit := f.unit
  orthonormal := f.orthonormal
  fixes_unit := f.fixes_unit
  fixes_row := by intro i; simpa only [Function.comp_apply, hRows] using f.fixes_row i
  triangular := by intro i j hij; simpa only [Function.comp_apply, hRows] using f.triangular i j hij
  diagonal := by intro i; simpa only [Function.comp_apply, hRows] using f.diagonal i

theorem orthonormal_snoc_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} {u : Fin r → E} (hu : Orthonormal ℂ u) (v : E) (hv : ‖v‖ = 1)
    (hvu : ∀ i, ⟪v, u i⟫ = 0) : Orthonormal ℂ (Fin.snoc u v) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i using Fin.lastCases with
  | cast i =>
    cases j using Fin.lastCases with
    | cast j => simpa using (orthonormal_iff_ite.mp hu i j)
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ite_false]
      exact inner_eq_zero_symm.mpr (hvu i)
  | last =>
    cases j using Fin.lastCases with
    | cast j =>
      have hNe : Fin.last r ≠ j.castSucc := by
        intro h
        have hVal := congrArg Fin.val h
        exact (Nat.ne_of_lt j.isLt) hVal.symm
      simpa only [Fin.snoc_last, Fin.snoc_castSucc, hNe, ite_false] using hvu j
    | last => simp [inner_self_eq_norm_sq_to_K, hv]

end PeriodicBands
