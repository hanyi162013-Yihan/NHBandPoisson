module

public import NHBandPoisson.GinibreJacobiBorderStability
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The normalizing factor for the columns cancels from the Jacobi
determinant as the reciprocal of the raw Gram determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
local notation "A" => Matrix I I ℂ
local notation "W" => Matrix I F ℂ
local notation "B" => Matrix F F ℂ

theorem det_ginibreJacobiMatrix_normalizer_mul_gram (T : A) (C : W) (R : B)
    (hR : (C*R)ᴴ*(C*R)=1) :
    ((C*R)ᴴ*T*(C*R)).det*(Cᴴ*C).det=(Cᴴ*T*C).det := by
  have hNorm : (Rᴴ*(Cᴴ*C)*R).det=1 := by
    rw [show Rᴴ*(Cᴴ*C)*R=(C*R)ᴴ*(C*R) by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],
      hR,Matrix.det_one]
  simp only [Matrix.det_mul,Matrix.det_conjTranspose] at hNorm
  have he : (C*R)ᴴ*T*(C*R)=Rᴴ*(Cᴴ*T*C)*R := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  calc
    _ = (Cᴴ*T*C).det*(star R.det*(Cᴴ*C).det*R.det) := by ring
    _ = _ := by simpa only [mul_one] using congrArg (fun x ↦ (Cᴴ*T*C).det*x) hNorm

theorem det_ginibreJacobiMatrix_normalizer_eq_div (T : A) (C : W) (R : B)
    (hR : (C*R)ᴴ*(C*R)=1) :
    ((C*R)ᴴ*T*(C*R)).det=(Cᴴ*T*C).det/(Cᴴ*C).det := by
  have hGram : (Cᴴ*C).det≠0 := by
    have he : (Rᴴ*(Cᴴ*C)*R).det=1 := by
      rw [show Rᴴ*(Cᴴ*C)*R=(C*R)ᴴ*(C*R) by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],
        hR,Matrix.det_one]
    intro hz
    rw [Matrix.det_mul,Matrix.det_mul,hz,mul_zero,zero_mul] at he
    exact zero_ne_one he
  exact (eq_div_iff hGram).mpr (det_ginibreJacobiMatrix_normalizer_mul_gram T C R hR)

end NHBandPoisson
