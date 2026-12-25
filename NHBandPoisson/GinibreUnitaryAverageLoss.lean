module

public import NHBandPoisson.SchurFlagTraceLogBound
public import NHBandPoisson.ComplexUnitaryHaar

/-! Determinant loss for the average of three unitaries in Lemma 11.14. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreUnitaryTripleAverage (A B C : ComplexUnitary (Fin k)) : M :=
  (1/3 : ℂ) • (A.val+B.val+C.val)

def ginibreHilbertSchmidtSq (X : M) : ℝ :=
  (Xᴴ*X).trace.re

theorem ginibreUnitaryTripleAverage_gramDeficit (A B C : ComplexUnitary (Fin k)) :
    1 - (ginibreUnitaryTripleAverage A B C)ᴴ * ginibreUnitaryTripleAverage A B C =
      (1/9 : ℂ) • (((A.val-B.val)ᴴ * (A.val-B.val)) + ((A.val-C.val)ᴴ * (A.val-C.val)) +
        ((B.val-C.val)ᴴ * (B.val-C.val))) := by
  simp only [ginibreUnitaryTripleAverage,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,complexUnitary_conjTranspose_mul]
  have h : star (1/3 : ℂ) = 1/3 := by norm_num
  rw [h]
  module

theorem trace_re_ginibreUnitaryTripleAverage_gramDeficit (A B C : ComplexUnitary (Fin k)) :
    (1 - (ginibreUnitaryTripleAverage A B C)ᴴ * ginibreUnitaryTripleAverage A B C).trace.re =
      (ginibreHilbertSchmidtSq (A.val-B.val) + ginibreHilbertSchmidtSq (A.val-C.val) +
        ginibreHilbertSchmidtSq (B.val-C.val))/9 := by
  rw [ginibreUnitaryTripleAverage_gramDeficit]
  unfold ginibreHilbertSchmidtSq
  simp only [Matrix.trace_smul,Matrix.trace_add]
  have h : (1/9:ℂ) = ((1/9:ℝ):ℂ) := by norm_num
  rw [h,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Complex.add_re]
  ring

theorem det_re_conjTranspose_mul_norm_sq (A : M) :
    (Aᴴ*A).det.re = ‖A.det‖^2 := by
  rw [Matrix.det_mul,Matrix.det_conjTranspose,mul_comm]
  change (A.det * (starRingEnd ℂ) A.det).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The overlap loss has the constant (1/18) appearing in the ordinary determinant estimate. -/
theorem norm_det_ginibreUnitaryTripleAverage_le (A B C : ComplexUnitary (Fin k)) :
    ‖(ginibreUnitaryTripleAverage A B C).det‖ ≤ Real.exp (-(
      ginibreHilbertSchmidtSq (A.val-B.val) + ginibreHilbertSchmidtSq (A.val-C.val) +
      ginibreHilbertSchmidtSq (B.val-C.val))/18) := by
  let F := ginibreUnitaryTripleAverage A B C
  by_cases h : F.det = 0
  · change ‖F.det‖ ≤ _
    rw [h,norm_zero]
    exact (Real.exp_pos _).le
  have hU : IsUnit (Fᴴ*F) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact (isUnit_iff_ne_zero.mpr (by simpa using h)).mul (isUnit_iff_ne_zero.mpr h)
  have hP : (Fᴴ*F).PosDef :=
    (Matrix.posSemidef_conjTranspose_mul_self F).posDef_iff_isUnit.mpr hU
  have hLog := log_det_re_le_trace_re_sub_card (Fᴴ*F) hP
  rw [det_re_conjTranspose_mul_norm_sq,Real.log_pow,Fintype.card_fin] at hLog
  have hTrace := trace_re_ginibreUnitaryTripleAverage_gramDeficit A B C
  change (1 - Fᴴ*F).trace.re = _ at hTrace
  rw [Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,Complex.sub_re,Complex.natCast_re] at hTrace
  apply (Real.log_le_log_iff (norm_pos_iff.mpr h) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  norm_num at hLog
  linarith only [hTrace,hLog]

end NHBandPoisson
