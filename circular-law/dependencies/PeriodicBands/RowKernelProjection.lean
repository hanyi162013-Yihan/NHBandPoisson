module

public import PeriodicBands.RightInverseGramBound
public import PeriodicBands.ProjectionRangeFrame
public import Mathlib.LinearAlgebra.Trace

/-! # The actual orthogonal projection onto a full-row-rank matrix kernel -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def rowKernelMatrix {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  1 - A.conjTranspose * (A * A.conjTranspose)⁻¹ * A

theorem row_kernel_matrix_is_projection {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (hGram : (A * A.conjTranspose).PosDef) : IsStarProjection (rowKernelMatrix A) := by
  let H := A * A.conjTranspose
  let R := H⁻¹
  let P := A.conjTranspose * R * A
  have hH : H.PosDef := hGram
  have hUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hRH : R * H = 1 := Matrix.nonsing_inv_mul H hUnit
  have hRStar : R.conjTranspose = R := hH.inv.isHermitian
  have hSquare : P * P = P := by
    change (A.conjTranspose * R * A) * (A.conjTranspose * R * A) = _
    calc
      _ = A.conjTranspose * (R * H * R) * A := by dsimp only [H]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hRH, one_mul]
  have hStar : star P = P := by
    change (A.conjTranspose * R * A).conjTranspose = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRStar]
    simp only [P, Matrix.mul_assoc]
  exact (show IsStarProjection P from ⟨hSquare, hStar⟩).one_sub

theorem row_kernel_matrix_annihilated {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (hGram : (A * A.conjTranspose).PosDef) : A * rowKernelMatrix A = 0 := by
  let H := A * A.conjTranspose
  have hUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit
  have hHR : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hUnit
  calc
    _ = A - (H * H⁻¹) * A := by
      simp only [rowKernelMatrix, Matrix.mul_sub, Matrix.mul_one]
      congr 1
      simp only [H, Matrix.mul_assoc]
    _ = 0 := by rw [hHR, Matrix.one_mul, sub_self]

theorem row_kernel_matrix_trace {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (hGram : (A * A.conjTranspose).PosDef) : (rowKernelMatrix A).trace = (w : ℂ) - n := by
  let H := A * A.conjTranspose
  let R := H⁻¹
  have hUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit
  have hRH : R * H = 1 := Matrix.nonsing_inv_mul H hUnit
  have hTrace : (A.conjTranspose * R * A).trace = (n : ℂ) := by
    calc
      _ = (A.conjTranspose * (R * A)).trace := by rw [Matrix.mul_assoc]
      _ = (R * A * A.conjTranspose).trace := Matrix.trace_mul_comm _ _
      _ = (R * H).trace := by rw [Matrix.mul_assoc]
      _ = (n : ℂ) := by rw [hRH, Matrix.trace_one, Fintype.card_fin]
  rw [rowKernelMatrix, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  exact congrArg (fun z : ℂ => (w : ℂ) - z) hTrace

theorem row_kernel_projection_finrank {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (hGram : (A * A.conjTranspose).PosDef) :
    Module.finrank ℂ (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (rowKernelMatrix A)).range = w - n := by
  let R := Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (rowKernelMatrix A)
  have hR : IsStarProjection R := (row_kernel_matrix_is_projection A hGram).map
    (Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ))
  have hTrace : R.toLinearMap.trace ℂ (EuclideanSpace ℂ (Fin w)) = (rowKernelMatrix A).trace := by
    change (LinearMap.trace ℂ _) (Matrix.toEuclideanLin (rowKernelMatrix A)) = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq _ _
  have hRank := starProjection_trace_eq_range_finrank R hR
  rw [hTrace, row_kernel_matrix_trace A hGram] at hRank
  have hReal := congrArg Complex.re hRank
  simp only [Complex.sub_re, Complex.natCast_re] at hReal
  have hEqReal : (n : ℝ) + (Module.finrank ℂ R.range : ℝ) = w := by linarith
  have hEqNat : n + Module.finrank ℂ R.range = w := by exact_mod_cast hEqReal
  change Module.finrank ℂ R.range = w - n
  omega

end PeriodicBands
