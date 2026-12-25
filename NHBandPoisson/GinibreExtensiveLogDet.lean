module

public import NHBandPoisson.GinibreComplexFrobenius
public import NHBandPoisson.GinibreLogDetDerivative
public import NHBandPoisson.GinibreL2InversePerturbation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A logarithm along the affine matrix path has a dimension-independent quadratic remainder. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Interval

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℂ

def ginibreAffineDetLog (E : M) : ℂ :=
  ∫ t in (0:ℝ)..1, (((1:M)+(t:ℂ) • E)⁻¹*E).trace

theorem exp_and_norm_ginibreAffineDetLog (E : M) (hE : ‖E‖≤1/2) :
    Complex.exp (ginibreAffineDetLog E)=((1:M)+E).det ∧
      ‖ginibreAffineDetLog E-E.trace‖≤2*ginibreComplexFrobeniusSq E := by
  let A (t : ℝ) := (1:M)+(t:ℂ) • E
  let g (t : ℝ) := ((A t)⁻¹*E).trace
  let L (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  let d (t : ℝ) := (A t).det
  let f (t : ℝ) := Complex.exp (-L t)*d t
  have hN (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : ‖(t:ℂ) • E‖≤1/2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans hE
  have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
  have hInv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      IsUnit (A t).det ∧ ‖(A t)⁻¹‖≤2 := by
    have hr : ‖(1:M)⁻¹‖*‖A t-1‖≤1/2 := by
      simpa only [A,hOne,norm_one,one_mul,add_sub_cancel_left] using hN t ht
    have hh := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) (A t)
      (by simp) (show (1/2:ℝ)<1 by norm_num) hr
    simpa only [hOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using hh
  have hA : Continuous A := by
    unfold A
    fun_prop
  have hTrace : Continuous (fun B : M ↦ (B*E).trace) :=
    (continuous_id.mul continuous_const).matrix_trace
  have hg (t : ℝ) : g t=((A t).det)⁻¹*((A t).adjugate*E).trace := by
    unfold g
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  have hAdj : Continuous (fun t ↦ ((A t).adjugate*E).trace) :=
    hTrace.comp hA.matrix_adjugate
  have hmg : Measurable g := by
    rw [funext hg]
    exact hA.matrix_det.measurable.inv.mul hAdj.measurable
  have hgc (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ContinuousAt g t := by
    rw [funext hg]
    exact (hA.matrix_det.continuousAt.inv₀ (hInv t ht).1.ne_zero).mul hAdj.continuousAt
  have hL (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt L (g t) t := by
    have hC : ContinuousOn g (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      intro s hs
      exact (hgc s ⟨hs.1,hs.2.trans ht.2⟩).continuousWithinAt
    exact intervalIntegral.integral_hasDerivAt_right hC.intervalIntegrable
      hmg.aestronglyMeasurable.stronglyMeasurableAtFilter (hgc t ht)
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt d (d t*g t) t := by
    exact (hasDerivAt_affine_matrix_det E (t:ℂ) (hInv t ht).1).comp_ofReal
  have hf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have h := ((hL t ht).neg.cexp).fun_mul (hd t ht)
    convert h using 1
    ring
  have hf₁ : f 1=f 0 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ (hf t ht).hasDerivWithinAt)
      (show ∀ t∈Ico (0:ℝ) 1, ‖(0:ℂ)‖≤0 by simp)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hf₀ : f 0=1 := by simp [f,L,d,A]
  have hRatio : Complex.exp (L 1)=d 1 := by
    have h : Complex.exp (-L 1)*d 1=1 := hf₁.trans hf₀
    rw [Complex.exp_neg] at h
    have h' := (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero (L 1))).mp h
    simpa using h'.symm
  have hBound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖g t-E.trace‖≤2*ginibreComplexFrobeniusSq E := by
    have htt := Ico_subset_Icc_self ht
    have hEq : (A t)⁻¹*E+(t:ℂ) • ((A t)⁻¹*E*E)=E := by
      have h := congrArg (fun x : M ↦ x*E) (Matrix.nonsing_inv_mul (A t) (hInv t htt).1)
      simpa only [A,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
        Matrix.smul_mul,Matrix.one_mul] using h
    have hSub : (A t)⁻¹*E-E = -(t:ℂ) • ((A t)⁻¹*E*E) := by
      rw [neg_smul]
      nth_rw 2 [← hEq]
      abel
    change ‖((A t)⁻¹*E).trace-E.trace‖≤_
    rw [← Matrix.trace_sub,hSub,Matrix.trace_smul,smul_eq_mul,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_of_nonneg ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans ?_
    exact (norm_trace_ginibreComplexFrobeniusSq_bound (A t)⁻¹ E).trans
      (mul_le_mul_of_nonneg_right (hInv t htt).2 (ginibreComplexFrobeniusSq_nonneg E))
  let G (t : ℝ) := L t-(t:ℂ)*E.trace
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt G (g t-E.trace) t := by
    have ht' := (hasDerivAt_id (t:ℂ)).comp_ofReal.mul_const E.trace
    simpa only [G,id_eq,one_mul] using (hL t ht).fun_sub ht'
  have hErr := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hG t ht).hasDerivWithinAt) hBound
  constructor
  · simpa only [L,g,d,A,ginibreAffineDetLog,Complex.ofReal_one,one_smul] using hRatio
  · simpa [G,L,g,A,ginibreAffineDetLog] using hErr

end NHBandPoisson
