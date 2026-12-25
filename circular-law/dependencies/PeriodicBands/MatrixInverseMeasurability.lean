module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Borel actual matrix inversion, including singular samples

The determinant/adjugate formula makes the total nonsingular inverse
measurable. No continuity across singular matrices is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrix_actual_inverse_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℂ => A⁻¹) := by
  have hDet : Measurable (fun A : Matrix ι ι ℂ => A.det) := by
    have h : Continuous (fun A : Matrix ι ι ℂ => A.det) := by fun_prop
    exact h.measurable
  have hAdj : Measurable (fun A : Matrix ι ι ℂ => A.adjugate) := by
    have h : Continuous (fun A : Matrix ι ι ℂ => A.adjugate) := by fun_prop
    exact h.measurable
  have hEq : (fun A : Matrix ι ι ℂ => A⁻¹) = fun A => A.det⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hEq]
  exact hDet.inv.smul hAdj

theorem schur_pivot_measurable {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun x => D x - C x * (A x)⁻¹ * B x) := by
  have hInv := matrix_actual_inverse_measurable.comp hA
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  fun_prop

theorem matrix_fromBlocks_measurable {Ω ι κ : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x)) := by
  apply Measurable.of_eval_matrix
  intro i j
  cases i <;> cases j
  · exact hA.eval_matrix
  · exact hB.eval_matrix
  · exact hC.eval_matrix
  · exact hD.eval_matrix

theorem matrix_isUnit_measurableSet {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MeasurableSet {A : Matrix ι ι ℂ | IsUnit A} := by
  have hDet : Continuous (fun A : Matrix ι ι ℂ => A.det) := by fun_prop
  have hZero : IsClosed {A : Matrix ι ι ℂ | A.det = 0} := isClosed_eq hDet continuous_const
  simpa only [Set.compl_setOf, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using hZero.measurableSet.compl

theorem matrix_inverse_failure_measurableSet {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (A : Ω → Matrix ι ι ℂ) (hA : Measurable A) (R : ℝ) :
    MeasurableSet {x | ¬IsUnit (A x) ∨ R < ‖(A x)⁻¹‖} := by
  have hUnit : MeasurableSet {x | IsUnit (A x)} := hA matrix_isUnit_measurableSet
  have hNorm : Measurable (fun x => ‖(A x)⁻¹‖) := (matrix_actual_inverse_measurable.comp hA).norm
  exact hUnit.compl.union (measurableSet_lt measurable_const hNorm)

end PeriodicBands
