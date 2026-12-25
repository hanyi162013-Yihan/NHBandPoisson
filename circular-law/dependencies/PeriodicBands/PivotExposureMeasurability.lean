module

public import PeriodicBands.PivotRelativeLogDetAssembly
public import PeriodicBands.MatrixInverseMeasurability
public import PeriodicBands.CoarseOutsideMatrix
public import PeriodicBands.ConditionalDeterminantTail

/-! # The actual exposed residual and its norm/volume good event are measurable -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem pivot_sheared_exposure_measurable {r s : ℕ} (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ) : Measurable (pivotShearedExposure X Y) := by
  have h : Continuous (pivotShearedExposure X Y) := by unfold pivotShearedExposure; fun_prop
  exact h.measurable

theorem pivot_exposed_correction_measurable {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin s) ℂ) (Y : Matrix (Fin s) (Fin r) ℂ) :
    Measurable (pivotExposedCorrection K X Y) := by
  have hM := pivot_sheared_exposure_measurable X Y
  have hA : Measurable (fun H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ =>
      K + H.submatrix Sum.inl Sum.inl) := measurable_const.add (matrix_submatrix_measurable _ _)
  have hB := (matrix_submatrix_measurable Sum.inl Sum.inr).comp hM
  have hC := (matrix_submatrix_measurable Sum.inr Sum.inl).comp hM
  have hD := (matrix_submatrix_measurable Sum.inr Sum.inr).comp hM
  exact schur_pivot_measurable _ _ _ _ hA hB hC hD

theorem pivot_exposure_good_measurableSet {Ω : Type*} [MeasurableSpace Ω] {r s : ℕ}
    (N : ℕ) (B : ℝ) (H : Ω → Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) (hH : Measurable H) :
    MeasurableSet {ω | ‖H ω‖ ≤ (N : ℝ) ^ 2 ∧
      graphLogVolume (H ω) ≤ (N : ℝ) * (1 + Real.log (1 + B)) / 2} := by
  exact (measurableSet_le hH.norm measurable_const).inter
    (measurableSet_le (graphLogVolume_measurable.comp hH) measurable_const)

end PeriodicBands
