module

public import PeriodicBands.GraphVolumeEnergy
public import Mathlib.Algebra.BigOperators.Field

/-! # A logarithmic determinant bound from the average positive trace

The scalar proof uses only the tangent inequality for log, avoiding a
separate arithmetic-geometric mean or Jensen assumption.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sum_log_le_card_log_bound {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) {b : ℝ} (hb : 0 < b)
    (hSum : (∑ i, x i) ≤ (Fintype.card ι : ℝ) * b) :
    (∑ i, Real.log (x i)) ≤ (Fintype.card ι : ℝ) * Real.log b := by
  classical
  have hEach (i : ι) : Real.log (x i) ≤ Real.log b + x i / b - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hx i) hb)
    rw [Real.log_div (hx i).ne' hb.ne'] at h
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hDiv : (∑ i, x i) / b ≤ (Fintype.card ι : ℝ) := (div_le_iff₀ hb).mpr hSum
  linarith

theorem positive_det_one_add_real_eigenproduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) :
    (Matrix.det (1 + H)).re = ∏ i, (1 + hH.isHermitian.eigenvalues i) := by
  have hDet := congrArg Complex.re (hermitian_det_one_add_eigenproduct H hH.isHermitian)
  have hComplex : (∏ i, (1 + (RCLike.ofReal (hH.isHermitian.eigenvalues i) : ℂ))) =
      RCLike.ofReal (∏ i, (1 + hH.isHermitian.eigenvalues i)) := by
    rw [RCLike.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [RCLike.ofReal_add, RCLike.ofReal_one]
  rw [hComplex] at hDet
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using hDet

theorem positive_log_det_one_add_le_trace_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) {T : ℝ} (hT : 0 ≤ T)
    (hTrace : H.trace.re ≤ (Fintype.card ι : ℝ) * T) :
    Real.log (Matrix.det (1 + H)).re ≤ (Fintype.card ι : ℝ) * Real.log (1 + T) := by
  have hTraceEq : H.trace.re = ∑ i, hH.isHermitian.eigenvalues i := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  have hPos (i : ι) : 0 < 1 + hH.isHermitian.eigenvalues i := by
    linarith [hH.eigenvalues_nonneg i]
  rw [positive_det_one_add_real_eigenproduct H hH, Real.log_prod (fun i _ => (hPos i).ne')]
  apply sum_log_le_card_log_bound _ hPos (by linarith : 0 < 1 + T)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hTraceEq]
  nlinarith

end PeriodicBands
