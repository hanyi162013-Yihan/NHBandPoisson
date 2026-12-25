module

public import NHBandPoisson.GinibreFrameSmoothClosedLikelihood
public import Mathlib.Analysis.Complex.Exponential

/-! Multiplicative closure cancels the first-order traces of the
triangular frame increments and their inverses. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "F" => Fin k
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix F F ℂ

private theorem norm_sum_ginibre_closed_exp_minus_one_le
    (u : J → F → ℝ) (hClosed : ∀ j, (∑ i, u i j)=0) (hu : ∀ i j, |u i j|≤1) :
    ‖∑ i, ∑ j, (Complex.ofReal (Real.exp (u i j))-1)‖≤∑ i, ∑ j, (u i j)^2 := by
  have hZero : (∑ i, ∑ j, (u i j:ℂ))=0 := by
    rw [Finset.sum_comm]
    simp only [← Complex.ofReal_sum,hClosed,Complex.ofReal_zero,Finset.sum_const_zero]
  have hEq : (∑ i, ∑ j, (Complex.ofReal (Real.exp (u i j))-1))=
      ∑ i, ∑ j, Complex.ofReal (Real.exp (u i j)-1-u i j) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Finset.sum_sub_distrib,hZero,sub_zero]
  rw [hEq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_exp_sub_one_sub_id_le (hu i j)

theorem ginibreFrameTriangular_inv_diag (x : X) (i : F) :
    (ginibreFrameTriangular x)⁻¹ i i=Complex.ofReal (Real.exp (-(x.1 i/2))) := by
  let g := ginibreFrameTriangular x
  have hG : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp (isUnit_ginibreFrameTriangular x)
  let : Invertible g := ((Matrix.isUnit_iff_isUnit_det g).mpr hG).invertible
  have hT : g.IsLowerTriangular := ginibreFrameTriangular_lower x
  have hTi : g⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hT
  have h := ginibreLowerTriangular_mul_diag g g⁻¹ hT hTi i
  rw [Matrix.mul_nonsing_inv _ hG,Matrix.one_apply_eq] at h
  have he := eq_inv_of_mul_eq_one_right h.symm
  change g⁻¹ i i=_
  rw [he,show g i i=Complex.ofReal (Real.exp (x.1 i/2)) from ginibreFrameTriangular_diag _ _,
    Real.exp_neg,Complex.ofReal_inv]

theorem norm_sum_trace_ginibreFrameCloseCoordinates_minus_one_le (x : Fin n → X)
    (hSize : ∀ i j, |(ginibreFrameCloseCoordinates x i).1 j/2|≤1) :
    let y := ginibreFrameCloseCoordinates x
    let g (i : J) := ginibreFrameTriangular (y i)
    let D := ∑ i, ∑ j, ((y i).1 j/2)^2
    ‖∑ i, (g i-1).trace‖≤D ∧ ‖∑ i, ((g i)⁻¹-1).trace‖≤D := by
  intro y g D
  let u (i : J) (j : F) := (y i).1 j/2
  have hu : ∀ i j, |u i j|≤1 := hSize
  have hZero (j : F) : (∑ i, u i j)=0 := by
    unfold u y
    rw [← Finset.sum_div,ginibreFrameCloseCoordinates_diag_sum_zero,zero_div]
  have h₁ := norm_sum_ginibre_closed_exp_minus_one_le u hZero hu
  have h₂ := norm_sum_ginibre_closed_exp_minus_one_le (fun i j ↦ -u i j)
    (fun j ↦ by simp only [Finset.sum_neg_distrib,hZero,neg_zero])
    (fun i j ↦ by simpa only [abs_neg] using hu i j)
  unfold D
  constructor
  · simpa only [g,Matrix.trace,Matrix.diag,Matrix.sub_apply,Matrix.one_apply_eq,
      ginibreFrameTriangular_diag,u] using h₁
  · simpa only [g,Matrix.trace,Matrix.diag,Matrix.sub_apply,Matrix.one_apply_eq,
      ginibreFrameTriangular_inv_diag,neg_sq,u] using h₂

theorem norm_sum_trace_ginibreFrameClosedTangentField_minus_one_le {k₀ : ℕ}
    (x : GinibreHermitianComponent (k₀+1) → RingIncrements (n+1))
    (hSize : ∀ i j, |(ginibreFrameClosedTangentField x i).1 j/2|≤1) :
    let y := ginibreFrameClosedTangentField x
    let g (i : J) := ginibreFrameTriangular (y i)
    let D := ∑ i, ∑ j, ((y i).1 j/2)^2
    ‖∑ i, (g i-1).trace‖≤D ∧ ‖∑ i, ((g i)⁻¹-1).trace‖≤D :=
  norm_sum_trace_ginibreFrameCloseCoordinates_minus_one_le _ hSize

end NHBandPoisson
