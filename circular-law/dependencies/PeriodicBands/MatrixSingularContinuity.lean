module

public import PeriodicBands.MatrixSingularWeyl
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Ordered singular values are Lipschitz and define Borel events -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrix_singular_le_add_norm_sub (A B : Matrix ι κ ℂ) (i : ℕ) :
    matrixSingularValues A i ≤ matrixSingularValues B i + ‖A - B‖ := by
  have h := matrix_singular_add_le B (A - B) i 0
  rw [add_sub_cancel, Nat.add_zero] at h
  exact h.trans (add_le_add le_rfl (singular_value_le_operator_norm (A - B).toEuclideanLin 0))

theorem matrix_singular_lipschitz (i : ℕ) :
    LipschitzWith 1 (fun A : Matrix ι κ ℂ => matrixSingularValues A i) := by
  apply LipschitzWith.of_le_add_mul
  intro A B
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using matrix_singular_le_add_norm_sub A B i

theorem matrix_singular_continuous (i : ℕ) :
    Continuous (fun A : Matrix ι κ ℂ => matrixSingularValues A i) :=
  (matrix_singular_lipschitz i).continuous

theorem matrix_singular_measurable (i : ℕ) :
    Measurable (fun A : Matrix ι κ ℂ => matrixSingularValues A i) :=
  (matrix_singular_continuous i).measurable

theorem matrix_singular_lower_event_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix ι κ ℂ) (hA : Measurable A) (i : ℕ) (t : ℝ) :
    MeasurableSet {x | matrixSingularValues (A x) i < t} :=
  measurableSet_lt ((matrix_singular_measurable i).comp hA) measurable_const

end PeriodicBands
