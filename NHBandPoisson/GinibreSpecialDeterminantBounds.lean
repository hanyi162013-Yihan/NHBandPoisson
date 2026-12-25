module

public import NHBandPoisson.SchurFlagTraceLogBound

/-! A determinant bound from the mean square singular value, used for the special factor. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem det_re_adjoint_mul_self (A : M) :
    (Aᴴ*A).det.re = ‖A.det‖^2 := by
  rw [Matrix.det_mul,Matrix.det_conjTranspose,mul_comm]
  change (A.det * conj A.det).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The geometric mean of the squared singular values is bounded by their arithmetic mean. -/
theorem norm_det_sq_le_meanGramTrace_pow (A : M) (hCard : 0 < Fintype.card I) :
    ‖A.det‖^2 ≤ ((Aᴴ*A).trace.re / (Fintype.card I : ℝ))^(Fintype.card I) := by
  let d := Fintype.card I
  let K := Aᴴ*A
  let t := K.trace.re
  have hd : 0 < (d:ℝ) := by exact_mod_cast hCard
  by_cases hD : A.det = 0
  · rw [hD,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact pow_nonneg (div_nonneg
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1 hd.le) _
  have hUnit : IsUnit K.det := by
    change IsUnit (Aᴴ*A).det
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact (isUnit_iff_ne_zero.mpr (by simpa using hD)).mul (isUnit_iff_ne_zero.mpr hD)
  have hK : K.PosDef := (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hUnit)
  let _ : Nonempty I := Fintype.card_pos_iff.mp hCard
  have ht : 0 < t := (Complex.pos_iff.mp hK.trace_pos).1
  let s : ℝ := (d:ℝ)/t
  have hs : 0 < s := div_pos hd ht
  let P := s • K
  have hP : P.PosDef := hK.smul hs
  have hTr : P.trace.re = (d:ℝ) := by
    change (s • K).trace.re = (d:ℝ)
    rw [Matrix.trace_smul,Complex.smul_re]
    change ((d:ℝ)/t)*t = (d:ℝ)
    exact div_mul_cancel₀ _ ht.ne'
  have hDet : P.det.re = s^d * ‖A.det‖^2 := by
    have hS : s • K = (s:ℂ) • K := by
      ext i j
      change s • K i j = (s:ℂ) * K i j
      exact Complex.real_smul
    change (s • K).det.re = _
    rw [hS,Matrix.det_smul,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (fun x : ℝ ↦ s^d*x) (det_re_adjoint_mul_self A)
  have hLog := log_det_re_le_trace_re_sub_card P hP
  change Real.log P.det.re ≤ P.trace.re - (d:ℝ) at hLog
  rw [hTr,sub_self] at hLog
  have hPos : 0 < P.det.re := by
    rw [hDet]
    exact mul_pos (pow_pos hs _) (sq_pos_of_pos (norm_pos_iff.mpr hD))
  have hOne : P.det.re ≤ 1 := (Real.log_le_log_iff hPos zero_lt_one).mp (by simpa using hLog)
  rw [hDet,mul_comm] at hOne
  have hBound := (le_div_iff₀ (pow_pos hs d)).mpr hOne
  change ‖A.det‖^2 ≤ (t/(d:ℝ))^d
  simpa only [← _root_.one_div_pow,s,one_div_div] using hBound

theorem norm_det_sq_le_exponential_of_gramTrace
    (A : M) (hCard : 0 < Fintype.card I) {b a : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a)
    (h : (Aᴴ*A).trace.re ≤ (Fintype.card I:ℝ)*b+a) :
    ‖A.det‖^2 ≤ b^(Fintype.card I) * Real.exp a := by
  let d := Fintype.card I
  have hd : 0 < (d:ℝ) := by exact_mod_cast hCard
  have hb' : 0 < b := by linarith
  have hT : 0 ≤ (Aᴴ*A).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  have hRatio : (Aᴴ*A).trace.re/(d:ℝ) ≤ b+a/(d:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    rw [add_mul,div_mul_cancel₀ _ hd.ne',mul_comm b]
    exact h
  calc
    _ ≤ ((Aᴴ*A).trace.re/(d:ℝ))^d := norm_det_sq_le_meanGramTrace_pow A hCard
    _ ≤ (b+a/(d:ℝ))^d := pow_le_pow_left₀ (div_nonneg hT hd.le) hRatio _
    _ = b^d * (1+a/((d:ℝ)*b))^d := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ b^d * (Real.exp (a/((d:ℝ)*b)))^d := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb'.le _)
      have hExp : 1+a/((d:ℝ)*b) ≤ Real.exp (a/((d:ℝ)*b)) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      exact pow_le_pow_left₀ (by positivity) hExp _
    _ = b^d * Real.exp (a/b) := by
      rw [← Real.exp_nat_mul]
      congr 2
      field_simp
    _ ≤ b^d * Real.exp a := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb'.le _)
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hb').mpr (le_mul_of_one_le_right ha hb))

end NHBandPoisson
