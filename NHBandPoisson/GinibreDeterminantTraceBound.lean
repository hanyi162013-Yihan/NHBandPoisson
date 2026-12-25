module

public import NHBandPoisson.GinibreComplexFrobenius
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! A determinant is controlled by the real trace and the squared Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem ginibre_re_star_mul_self (z : ℂ) : (star z*z).re=‖z‖^2 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
theorem ginibreComplexFrobeniusSq_eq_trace_re (A : M) :
    ginibreComplexFrobeniusSq A=(Aᴴ*A).trace.re := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,ginibre_re_star_mul_self,ginibreComplexFrobeniusSq]

theorem norm_det_le_exp_ginibreGramTrace (A : M) :
    ‖A.det‖^2≤Real.exp ((Aᴴ*A).trace.re-(Fintype.card I:ℝ)) := by
  let G := Aᴴ*A
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let ev (i : I) := hG.1.eigenvalues i
  have hev (i : I) : 0≤ev i := hG.eigenvalues_nonneg i
  have hDet : ‖A.det‖^2=∏ i, ev i := by
    calc
      _ = G.det.re := by
        change _=(Aᴴ*A).det.re
        rw [Matrix.det_mul,Matrix.det_conjTranspose,ginibre_re_star_mul_self]
      _ = _ := by
        rw [hG.isHermitian.det_eq_prod_eigenvalues]
        change (∏ i : I, (ev i:ℂ)).re=_
        rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hTrace : G.trace.re=∑ i, ev i := by
    rw [hG.isHermitian.trace_eq_sum_eigenvalues]
    change (∑ i : I, (ev i:ℂ)).re=_
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  change ‖A.det‖^2≤Real.exp (G.trace.re-(Fintype.card I:ℝ))
  rw [hDet,hTrace]
  calc
    _ ≤ ∏ i, Real.exp (ev i-1) := Finset.prod_le_prod₀ (fun i _ ↦ hev i) (fun i _ ↦ by
      simpa only [sub_add_cancel] using Real.add_one_le_exp (ev i-1))
    _ = _ := by rw [← Real.exp_sum,Finset.sum_sub_distrib]; simp

theorem norm_det_one_add_le_exp_ginibreTraceFrobenius (K : M) :
    ‖((1:M)+K).det‖≤Real.exp (K.trace.re+ginibreComplexFrobeniusSq K/2) := by
  have hG : ((1:M)+K)ᴴ*((1:M)+K)=(1:M)+K+Kᴴ+Kᴴ*K := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
    noncomm_ring
  have h := norm_det_le_exp_ginibreGramTrace ((1:M)+K)
  rw [hG,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_conjTranspose,
    Matrix.trace_one,Complex.add_re,Complex.add_re,Complex.add_re,Complex.star_def,Complex.conj_re,
    ← ginibreComplexFrobeniusSq_eq_trace_re] at h
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [← Real.exp_nat_mul]
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [Complex.natCast_re]
  push_cast
  ring

end NHBandPoisson
