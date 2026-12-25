module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The geometric mean of the squared translated diagonal entries
differs from the bulk squared center at second order in the displacements. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem abs_real_log_norm_one_add_sub_re_le {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    |Real.log ‖1+z‖-z.re| ≤ ‖z‖^2 := by
  have h₀ : ‖z‖<1 := hz.trans_lt (by norm_num)
  have h : (1-‖z‖)⁻¹≤2 := by
    rw [inv_le_comm₀ (sub_pos.mpr h₀) (by norm_num)]
    linarith only [hz]
  have hh := (Complex.abs_re_le_norm (Complex.log (1+z)-z)).trans
    (Complex.norm_log_one_add_sub_self_le h₀)
  rw [Complex.sub_re,Complex.log_re] at hh
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)])

private theorem abs_real_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x|≤1) :
    |Real.exp x-1| ≤ 2*|x| := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := (x:ℂ)) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)
  rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at h
  calc
    _ = |(Real.exp x-1-x)+x| := by ring_nf
    _ ≤ |Real.exp x-1-x|+|x| := abs_add_le _ _
    _ ≤ 2*|x| := by nlinarith only [h,mul_le_mul_of_nonneg_left hx (abs_nonneg x)]

set_option maxHeartbeats 11000000 in
theorem exists_crossoverSourcePositiveDeterminantalCenter {I : Type*} [Fintype I] [Nonempty I]
    (a : ℂ) (d : I → ℂ) (hTrace : ∑ i, d i=0) {B : ℝ} (hB : 0≤B) (hOff : ∀ i, ‖d i‖≤B) :
    ∃ q : ℝ, 0≤q ∧ q^Fintype.card I=∏ i, ‖a+d i‖^2 ∧ |q-‖a‖^2|≤16*B^2 := by
  let n := Fintype.card I
  have hn : 0<n := Fintype.card_pos
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let P := ∏ i, ‖a+d i‖^2
  by_cases hSmall : ‖a‖≤2*B
  · let q := P ^ (1/(n:ℝ))
    have hP : 0≤P := Finset.prod_nonneg fun i _ ↦ sq_nonneg _
    have hq : 0≤q := Real.rpow_nonneg hP _
    have hEq : q^n=P := by
      unfold q
      rw [← Real.rpow_natCast,← Real.rpow_mul hP,one_div,mul_comm, mul_inv_cancel₀ hn'.ne',Real.rpow_one]
    have hUpper : q≤9*B^2 := by
      apply le_of_pow_le_pow_left₀ hn.ne' (by positivity : 0≤9*B^2)
      rw [hEq]
      calc
        _ ≤ ∏ _i : I, (3*B)^2 := Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith only [hSmall,hOff i])) 2)
        _ = _ := by simp only [Finset.prod_const,Finset.card_univ,mul_pow,n]; norm_num
    have ha := pow_le_pow_left₀ (norm_nonneg a) hSmall 2
    refine ⟨q,hq,hEq,(abs_sub _ _).trans ?_⟩
    rw [abs_of_nonneg hq,abs_of_nonneg (sq_nonneg ‖a‖)]
    nlinarith only [hUpper,ha,sq_nonneg B]
  have ha : 0<‖a‖ := lt_of_le_of_lt (mul_nonneg (by norm_num) hB) (lt_of_not_ge hSmall)
  have ha₀ : a≠0 := norm_pos_iff.mp ha
  let x (i : I) := d i/a
  let b := B/‖a‖
  have hb : 0≤b := div_nonneg hB ha.le
  have hb₁ : b≤1/2 := (div_le_iff₀ ha).mpr (by linarith only [lt_of_not_ge hSmall])
  have hx (i : I) : ‖x i‖≤b := by unfold x; rw [norm_div]; exact div_le_div_of_nonneg_right (hOff i) ha.le
  have hTr : ∑ i, (x i).re=0 := by
    rw [← Complex.re_sum,show (∑ i,x i)=0 by unfold x; rw [← Finset.sum_div,hTrace,zero_div],Complex.zero_re]
  let s := ∑ i, Real.log ‖1+x i‖
  let u := 2*s/(n:ℝ)
  have hs : |s|≤(n:ℝ)*b^2 := by
    unfold s
    rw [← sub_zero (∑ i, Real.log ‖1+x i‖),← hTr,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |Real.log ‖1+x i‖-(x i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I,b^2 := Finset.sum_le_sum fun i _ ↦
        (abs_real_log_norm_one_add_sub_re_le ((hx i).trans hb₁)).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
  have hu : |u|≤2*b^2 := by
    unfold u
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos hn']
    apply (div_le_iff₀ hn').2
    linarith only [hs]
  have hu' : |u|≤1 := hu.trans (by nlinarith only [pow_le_pow_left₀ hb hb₁ 2])
  let q := ‖a‖^2*Real.exp u
  have hq : 0≤q := by unfold q; positivity
  have hNear (i : I) : 0<‖1+x i‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-(x i))
    rw [norm_one,norm_neg,sub_neg_eq_add] at h
    exact (by linarith only [(hx i).trans hb₁] : 0<1-‖x i‖).trans_le h
  have hFac (i : I) : ‖a+d i‖=‖a‖*‖1+x i‖ := by
    rw [← norm_mul]
    congr 1
    unfold x
    rw [mul_add,mul_one,div_eq_mul_inv,← mul_left_comm (d i),mul_inv_cancel₀ ha₀,mul_one]
  have hExp : Real.exp (2*s) = (∏ i, ‖1+x i‖)^2 := by
    rw [show Real.exp (2*s)=(Real.exp s)^2 from Real.exp_nat_mul s 2]
    congr 1
    unfold s
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hNear i)
  have hqEq : q^n=P := by
    unfold q P
    rw [mul_pow,← Real.exp_nat_mul,show (n:ℝ)*u=2*s by unfold u; field_simp, hExp]
    simp_rw [hFac,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow,n]
  refine ⟨q,hq,hqEq,?_⟩
  unfold q
  rw [← mul_sub_one,abs_mul,abs_of_nonneg (sq_nonneg ‖a‖)]
  calc
    _ ≤ ‖a‖^2*(2*(2*b^2)) := mul_le_mul_of_nonneg_left
      ((abs_real_exp_sub_one_le_two_mul_abs hu').trans (mul_le_mul_of_nonneg_left hu (by norm_num))) (sq_nonneg _)
    _ = 4*B^2 := by unfold b; field_simp; ring
    _ ≤ _ := by linarith only [sq_nonneg B]

theorem exists_crossoverSourcePositiveDeterminantalCenter_of_triangular {I : Type*}
    [Fintype I] [Nonempty I] [LinearOrder I] [DecidableEq I] (a : ℂ) (C : Matrix I I ℂ)
    (hTrace : C.trace=0) (hTri : (a • (1:Matrix I I ℂ)+C).IsUpperTriangular)
    {B : ℝ} (hB : 0≤B) (hDiag : ∀ i, ‖C i i‖≤B) :
    ∃ q : ℝ, 0≤q ∧ ‖(a • (1:Matrix I I ℂ)+C).det‖^2=q^Fintype.card I ∧ |q-‖a‖^2|≤16*B^2 := by
  obtain ⟨q,hq,hEq,hBound⟩ := exists_crossoverSourcePositiveDeterminantalCenter a (fun i ↦ C i i) hTrace hB hDiag
  refine ⟨q,hq,?_,hBound⟩
  rw [Matrix.det_of_isUpperTriangular hTri,norm_prod,← Finset.prod_pow]
  rw [hEq]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]

end NHBandPoisson
