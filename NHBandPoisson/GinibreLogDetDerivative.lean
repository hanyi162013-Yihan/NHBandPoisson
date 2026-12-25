module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Jacobi's formula and the principal log determinant along an affine line. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

section AffineDet

variable {J K : Type*} [Fintype J] [DecidableEq J] [NontriviallyNormedField K]
local notation "M" => Matrix J J K

theorem hasDerivAt_affine_matrix_det_zero (E : M) :
    HasDerivAt (fun z : K ↦ ((1:M)+z • E).det) E.trace 0 := by
  let p := ((1 : Matrix (J) (J) K[X]) + (Polynomial.X:K[X]) • E.map Polynomial.C).det
  have h := p.hasDerivAt (0:K)
  have hp : p.derivative.eval 0=E.trace := Matrix.derivative_det_one_add_X_smul E
  have he (z : K) : p.eval z = ((1:M)+z • E).det := by
    unfold p
    rw [eval_det,matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    by_cases hij : i=j <;> simp [hij,Matrix.smul_apply,smul_eq_mul] <;> exact mul_comm _ _
  rw [hp] at h
  simpa only [he] using h

theorem hasDerivAt_affine_matrix_det (E : M) (z : K) (hz : IsUnit ((1:M)+z • E).det) :
    HasDerivAt (fun t : K ↦ ((1:M)+t • E).det)
      (((1:M)+z • E).det*(((1:M)+z • E)⁻¹*E).trace) z := by
  let A := (1:M)+z • E
  let B := A⁻¹*E
  have hAt : HasDerivAt (fun t : K ↦ ((1:M)+t • B).det) B.trace (z-z) := by
    rw [sub_self]
    exact hasDerivAt_affine_matrix_det_zero B
  have hShift : HasDerivAt (fun t : K ↦ t-z) 1 z := (hasDerivAt_id z).sub_const _
  have hComp : HasDerivAt ((fun t : K ↦ ((1:M)+t • B).det) ∘ (fun t : K ↦ t-z)) (B.trace*1) z :=
    hAt.comp_of_eq z hShift rfl
  have h := hComp.const_mul A.det
  simp only [mul_one,Function.comp_apply] at h
  have he (t : K) : A.det*((1:M)+(t-z) • B).det = ((1:M)+t • E).det := by
    rw [← Matrix.det_mul]
    congr 1
    unfold B
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc A A⁻¹ E,
      Matrix.mul_nonsing_inv _ hz,Matrix.one_mul]
    unfold A
    rw [add_assoc,← add_smul,add_sub_cancel]
  simpa only [he,A,B] using h

end AffineDet

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem hasDerivAt_det_one_add_smul_zero (E : M) :
    HasDerivAt (fun z : ℂ ↦ ((1:M)+z • E).det) E.trace 0 :=
  hasDerivAt_affine_matrix_det_zero E

theorem hasDerivAt_det_one_add_smul (E : M) (z : ℂ) (hz : IsUnit ((1:M)+z • E).det) :
    HasDerivAt (fun t : ℂ ↦ ((1:M)+t • E).det)
      (((1:M)+z • E).det*(((1:M)+z • E)⁻¹*E).trace) z :=
  hasDerivAt_affine_matrix_det E z hz

theorem hasDerivAt_log_det_one_add_smul (E : M) (z : ℂ) (hz : ((1:M)+z • E).det ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ ↦ Complex.log (((1:M)+t • E).det))
      (((1:M)+z • E)⁻¹*E).trace z := by
  have h₀ : ((1:M)+z • E).det ≠ 0 := Complex.slitPlane_ne_zero hz
  have h := (Complex.hasDerivAt_log hz).comp z (hasDerivAt_det_one_add_smul E z (isUnit_iff_ne_zero.mpr h₀))
  simpa only [Function.comp_def,← mul_assoc,inv_mul_cancel₀ h₀,one_mul] using h

end NHBandPoisson
