module

public import PeriodicBands.SharpCoordinateMinor
public import PeriodicBands.SharpCoordinateChartEnergy
public import PeriodicBands.FrameCoordinateInverse
public import PeriodicBands.RectangularColumnPadding
public import EllipticLaw.Appendix.Hermitization

/-! # Appendix D.1: one maximum-volume frame chart satisfies every sharp estimate -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators ComplexOrder
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem frame_adjoint_column_minor {r k : ℕ} (U : Matrix (Fin k) (Fin r) ℂ) (c : Fin r → Fin k) :
    U.conjTranspose.submatrix id c = (U.submatrix c id).conjTranspose := by ext i j; rfl

theorem orthonormal_frame_has_maximal_ordered_row_minor {r k : ℕ}
    (U : Matrix (Fin k) (Fin r) ℂ) (hU : U.conjTranspose * U = 1) :
    ∃ c : Fin r ↪o Fin k, (U.submatrix c id).det ≠ 0 ∧
      ∀ d : Fin r → Fin k, ‖(U.submatrix d id).det‖ ≤ ‖(U.submatrix c id).det‖ := by
  obtain ⟨c₀, hc₀, hDet₀, hMax₀⟩ := coisometry_maximal_column_minor U.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using! hU)
  obtain ⟨c, e, he⟩ := injective_fin_tuple_sorted c₀ hc₀
  have hMat : U.submatrix c₀ id = (U.submatrix c id).submatrix e id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, he]
  have hEq : ‖(U.submatrix c₀ id).det‖ = ‖(U.submatrix c id).det‖ := by
    rw [hMat]
    exact norm_det_submatrix_equiv_equiv_complex e (Equiv.refl _) (U.submatrix c id)
  have hDet₀' : (U.submatrix c₀ id).det ≠ 0 := by
    rw [frame_adjoint_column_minor, Matrix.det_conjTranspose, star_ne_zero] at hDet₀
    exact hDet₀
  have hDet : (U.submatrix c id).det ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [← hEq]
    exact norm_ne_zero_iff.mpr hDet₀'
  refine ⟨c, hDet, ?_⟩
  intro d
  have h := hMax₀ d
  rw [frame_adjoint_column_minor, frame_adjoint_column_minor, Matrix.det_conjTranspose,
    Matrix.det_conjTranspose, norm_star, norm_star, hEq] at h
  exact h

theorem orthonormal_frame_maximum_coordinate_chart_D1 {r k : ℕ}
    (U : Matrix (Fin k) (Fin r) ℂ) (hU : U.conjTranspose * U = 1) :
    ∃ c : Fin r ↪o Fin k, IsUnit (U.submatrix c id) ∧
      (∀ d : Fin r → Fin k, ‖(U.submatrix d id).det‖ ≤ ‖(U.submatrix c id).det‖) ∧
      1 / Real.sqrt (k.choose r : ℝ) ≤ ‖(U.submatrix c id).det‖ ∧
      graphLogVolume (U.submatrix c id)⁻¹ ≤ Real.log (k.choose r : ℝ) / 2 + (r : ℝ) / 2 * Real.log 2 ∧
      matrixFrobeniusSq (U.submatrix c id)⁻¹ ≤ (r : ℝ) * ((k - r : ℕ) + 1) ∧
      ∀ i j, ‖(U * (U.submatrix c id)⁻¹) i j‖ ≤ 1 := by
  obtain ⟨c, hDet, hMax⟩ := orthonormal_frame_has_maximal_ordered_row_minor U hU
  have hUnit : IsUnit (U.submatrix c id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
  have hP : U.conjTranspose * U.conjTranspose.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using! hU
  have hMaxP : ∀ d : Fin r → Fin k,
      ‖(U.conjTranspose.submatrix id d).det‖ ≤ ‖(U.conjTranspose.submatrix id c).det‖ := by
    intro d
    simpa only [frame_adjoint_column_minor, Matrix.det_conjTranspose, norm_star] using! hMax d
  have hDetP : (U.conjTranspose.submatrix id c).det ≠ 0 := by
    rw [frame_adjoint_column_minor, Matrix.det_conjTranspose, star_ne_zero]
    exact hDet
  have hCut := coisometry_maximal_minor_choose_lower_bound U.conjTranspose hP c hMaxP
  have hLog := coisometry_maximal_minor_log_lower_bound U.conjTranspose hP c hMaxP
  rw [frame_adjoint_column_minor, Matrix.det_conjTranspose, norm_star] at hCut hLog
  have hVolume : graphLogVolume (U.submatrix c id) ≤ (r : ℝ) / 2 * Real.log 2 := by
    rw [← rectangularGraphLogVolume_square_eq]
    exact (ordered_row_restriction_graph_volume_le U c).trans_eq (orthonormal_frame_graph_volume U hU)
  have hInverse : graphLogVolume (U.submatrix c id)⁻¹ ≤ Real.log (k.choose r : ℝ) / 2 + (r : ℝ) / 2 * Real.log 2 := by
    rw [inverse_graphLogVolume_identity _ hUnit]
    linarith
  have hEnergy := coisometry_maximal_column_inverse_frobenius_bound U.conjTranspose hP c c.injective hDetP hMaxP
  rw [frame_adjoint_column_minor, ← Matrix.conjTranspose_nonsing_inv, matrixFrobeniusSq_conjTranspose] at hEnergy
  refine ⟨c, hUnit, hMax, hCut, hInverse, hEnergy, ?_⟩
  intro i j
  have hEntry := maximal_column_chart_entry_bound U.conjTranspose c hDetP hMaxP j i
  have hChart : maximalColumnChart U.conjTranspose c = (U * (U.submatrix c id)⁻¹).conjTranspose := by
    rw [maximalColumnChart, frame_adjoint_column_minor, ← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul]
  rw [hChart, Matrix.conjTranspose_apply, norm_star] at hEntry
  exact hEntry

end PeriodicBands
