module

public import NHBandPoisson.GinibreJacobianFrobenius
public import NHBandPoisson.GinibreLogDetDerivative
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! A relative log-determinant estimate independent of the number of angular sites. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℝ

omit [Nonempty J] in
private theorem isUnit_det_one_add_of_l2_norm_le_half (E : M) (hE : ‖E‖≤1/2) :
    IsUnit ((1:M)+E).det := by
  have h : ‖-E‖ < 1 := by rw [norm_neg]; linarith
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one h

private theorem l2_norm_nonsing_inv_one_add_le_two (E : M) (hE : ‖E‖≤1/2) :
    ‖((1:M)+E)⁻¹‖≤2 := by
  let A := (1:M)+E
  have hU : IsUnit A.det := isUnit_det_one_add_of_l2_norm_le_half E hE
  have hEq := Matrix.mul_nonsing_inv A hU
  change ((1:M)+E)*A⁻¹=1 at hEq
  rw [Matrix.add_mul,Matrix.one_mul] at hEq
  have hInv : A⁻¹=(1:M)-E*A⁻¹ := by rw [← hEq,add_sub_cancel_right]
  have h : ‖A⁻¹‖≤1+(1/2:ℝ)*‖A⁻¹‖ := calc
    ‖A⁻¹‖ = ‖(1:M)-E*A⁻¹‖ := congrArg norm hInv
    _ ≤ ‖(1:M)‖+‖E*A⁻¹‖ := norm_sub_le _ _
    _ ≤ 1+(1/2:ℝ)*‖A⁻¹‖ := by
      rw [norm_one]
      exact add_le_add_right ((norm_mul_le E A⁻¹).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) _
  change ‖A⁻¹‖≤2
  linarith

theorem abs_log_det_one_add_sub_trace_le_ginibreRealFrobeniusSq (E : M) (hE : ‖E‖≤1/2) :
    |Real.log ((1:M)+E).det-E.trace| ≤ 2*ginibreRealFrobeniusSq E := by
  let A (t : ℝ) := (1:M)+t • E
  let f (t : ℝ) := Real.log (A t).det-t*E.trace
  let g (t : ℝ) := -t*((A t)⁻¹*E*E).trace
  have hNorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • E‖≤1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hE
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have hU : IsUnit (A t).det := isUnit_det_one_add_of_l2_norm_le_half _ (hNorm t ht)
    have hD := (hasDerivAt_affine_matrix_det E t hU).log hU.ne_zero
    change HasDerivAt (fun u ↦ Real.log (A u).det)
      (((A t).det*((A t)⁻¹*E).trace)/(A t).det) t at hD
    have hCancel : ((A t).det*((A t)⁻¹*E).trace)/(A t).det = ((A t)⁻¹*E).trace := by
      rw [mul_comm, mul_div_cancel_right₀ _ hU.ne_zero]
    rw [hCancel] at hD
    have hId := (hasDerivAt_id t).mul_const E.trace
    have h := hD.sub hId
    change HasDerivAt f (((A t)⁻¹*E).trace-1*E.trace) t at h
    rw [one_mul,← Matrix.trace_sub] at h
    have hEq : (A t)⁻¹*E+t • ((A t)⁻¹*E*E)=E := by
      have hInv := congrArg (fun X : M ↦ X*E) (Matrix.nonsing_inv_mul (A t) hU)
      change ((A t)⁻¹*((1:M)+t • E))*E=(1:M)*E at hInv
      simpa only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
        Matrix.smul_mul,Matrix.one_mul] using hInv
    have hSub : (A t)⁻¹*E-E = - (t • ((A t)⁻¹*E*E)) := by
      nth_rw 2 [← hEq]
      abel
    simpa only [hSub,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul,neg_mul,g] using h
  have hBound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖g t‖≤2*ginibreRealFrobeniusSq E := by
    have hInv := l2_norm_nonsing_inv_one_add_le_two (t • E) (hNorm t (Ico_subset_Icc_self ht))
    change ‖(A t)⁻¹‖≤2 at hInv
    unfold g
    rw [norm_mul,norm_neg,Real.norm_of_nonneg ht.1,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans ?_
    exact (abs_trace_ginibreRealFrobeniusSq_bound (A t)⁻¹ E).trans
      (mul_le_mul_of_nonneg_right hInv (ginibreRealFrobeniusSq_nonneg E))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hDeriv t ht).hasDerivWithinAt) hBound
  have h0 : f 0=0 := by simp [f,A,Matrix.det_one]
  have h1 : f 1=Real.log ((1:M)+E).det-E.trace := by simp [f,A]
  simpa only [h0,h1,sub_zero,Real.norm_eq_abs] using h

theorem exists_ginibreJacobianPerturbation (A D R : M) (hA : IsUnit A.det)
    (hSmall : ‖A⁻¹*(D+R)‖≤1/2) (hCancel : (A⁻¹*D).trace=0) :
    ∃ ε : ℝ, |ε|≤|(A⁻¹*R).trace|+2*ginibreRealFrobeniusSq (A⁻¹*(D+R)) ∧
      |(A+D+R).det| = |A.det| * Real.exp ε := by
  let E := A⁻¹*(D+R)
  let ε := Real.log ((1:M)+E).det
  have hE : IsUnit ((1:M)+E).det := isUnit_det_one_add_of_l2_norm_le_half E hSmall
  have hTr : E.trace=(A⁻¹*R).trace := by
    unfold E
    rw [Matrix.mul_add,Matrix.trace_add,hCancel,zero_add]
  refine ⟨ε,?_,?_⟩
  · have h := abs_log_det_one_add_sub_trace_le_ginibreRealFrobeniusSq E hSmall
    change |ε-E.trace|≤_ at h
    calc
      _ ≤ |ε-E.trace|+|E.trace| := by
        simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add ε E.trace
      _ ≤ _ := by rw [← hTr,add_comm |E.trace|]; exact add_le_add_left h _
  · rw [Real.exp_log_eq_abs hE.ne_zero,← abs_mul,← Matrix.det_mul]
    have hMul : A*((1:M)+E)=A+D+R := by
      unfold E
      rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc A A⁻¹,Matrix.mul_nonsing_inv A hA,
        Matrix.one_mul,add_assoc]
    rw [hMul]

end NHBandPoisson
