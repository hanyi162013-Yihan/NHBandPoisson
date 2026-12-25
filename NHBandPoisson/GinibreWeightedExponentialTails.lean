module

public import NHBandPoisson.GinibreGaussianHermitianMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Chernoff bounds for the centered exponential sums appearing in
the Gaussian mass and quadratic-form couplings. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem weightedGamma_chernoffExponent {t : ℝ} (ht : 0≤t) :
    let s := min t 1/4
    2*s^2-s*t≤ -(min (t^2) t)/8 := by
  intro s
  by_cases h : t≤1
  · rw [show s=t/4 by simp [s,min_eq_left h],min_eq_left (by nlinarith [mul_nonneg ht (sub_nonneg.mpr h)] : t^2≤t)]
    ring_nf
    exact le_rfl
  · have h' : 1≤t := (lt_of_not_ge h).le
    rw [show s=(1:ℝ)/4 by simp [s,min_eq_right h'],min_eq_right
      (by nlinarith [mul_nonneg ht (sub_nonneg.mpr h')] : t≤t^2)]
    linarith

set_option maxHeartbeats 4600000 in
theorem measure_weighted_centeredGammaOne_ge_le {I : Type*} [Fintype I]
    (a : I→ℝ) (ha : ∀ i,|a i|≤1) {t : ℝ} (ht : 0≤t) :
    let N := (Fintype.card I:ℝ)
    (Measure.pi (fun _ : I ↦ gammaMeasure 1 1)) {x | N*t≤∑ i,a i*(x i-1)}≤
      ENNReal.ofReal (Real.exp (-N*min (t^2) t/8)) := by
  intro N
  let μ := Measure.pi (fun _ : I ↦ gammaMeasure 1 1)
  let F (x : I→ℝ) := ∑ i,a i*(x i-1)
  let s := min t 1/4
  let G (x : I→ℝ) := ENNReal.ofReal (Real.exp (s*(F x-N*t)))
  have hN : 0≤N := Nat.cast_nonneg _
  have hs : 0≤s := div_nonneg (le_min ht zero_le_one) (by norm_num)
  have hs' : s≤1/4 := div_le_div_of_nonneg_right (min_le_right t 1) (by norm_num)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i).sub_const _).const_mul _
  have hG : Measurable G := ((hF.sub_const _).const_mul _).exp.ennreal_ofReal
  have hSmall (i : I) : |s*a i|≤1/2 := by
    rw [abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ s*1 := mul_le_mul_of_nonneg_left (ha i) hs
      _ ≤ _ := by linarith
  have hPow (i : I) : (s*a i)^2≤s^2 := by
    rw [mul_pow]
    have H : (a i)^2≤(1:ℝ)^2 := sq_le_sq.mpr ((ha i).trans_eq abs_one.symm)
    simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left H (sq_nonneg s)
  have hS (x : I→ℝ) : s*F x=∑ i,(s*a i)*(x i-1) := by
    simp only [F,Finset.mul_sum,mul_assoc]
  have hMgf : (∫⁻ x,ENNReal.ofReal (Real.exp (s*F x)) ∂μ)≤
      ENNReal.ofReal (Real.exp (2*N*s^2)) := by
    simp_rw [hS]
    refine (lintegral_exp_weighted_centeredGammaOne_le (fun i ↦ s*a i) hSmall).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hSum : (∑ i,(s*a i)^2)≤N*s^2 := by
      refine (Finset.sum_le_sum (g:=fun _ ↦ s^2) (fun i _ ↦ hPow i)).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]
    nlinarith only [hSum]
  have hGexp (x : I→ℝ) : G x=ENNReal.ofReal (Real.exp (-(s*(N*t))))*
      ENNReal.ofReal (Real.exp (s*F x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    change ENNReal.ofReal (Real.exp (s*(F x-N*t)))=ENNReal.ofReal (Real.exp (-(s*(N*t))+s*F x))
    rw [mul_sub,sub_eq_add_neg,add_comm]
  change μ {x | N*t≤F x}≤_
  calc
    _ ≤ μ {x | 1≤G x} := by
      apply measure_mono
      intro x hx
      apply le_trans (b:=ENNReal.ofReal (Real.exp 0))
      · rw [Real.exp_zero,ENNReal.ofReal_one]
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_nonneg hs (sub_nonneg.mpr hx)))
    _ ≤ ∫⁻ x,G x ∂μ := meas_le_lintegral₀ hG.aemeasurable fun _ hx ↦ hx
    _ ≤ ENNReal.ofReal (Real.exp (-(s*(N*t))))*ENNReal.ofReal (Real.exp (2*N*s^2)) := by
      simp_rw [hGexp]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl hMgf)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have H := mul_le_mul_of_nonneg_left (weightedGamma_chernoffExponent ht) hN
      calc
        _ = N*(2*s^2-s*t) := by ring
        _ ≤ _ := H.trans_eq (by ring)

theorem measure_abs_weighted_centeredGammaOne_ge_le {I : Type*} [Fintype I]
    (a : I→ℝ) (ha : ∀ i,|a i|≤1) {t : ℝ} (ht : 0≤t) :
    let N := (Fintype.card I:ℝ)
    (Measure.pi (fun _ : I ↦ gammaMeasure 1 1)) {x | N*t≤|∑ i,a i*(x i-1)|}≤
      2*ENNReal.ofReal (Real.exp (-N*min (t^2) t/8)) := by
  intro N
  let μ := Measure.pi (fun _ : I ↦ gammaMeasure 1 1)
  let F (x : I→ℝ) := ∑ i,a i*(x i-1)
  change μ {x | N*t≤|F x|}≤_
  have hSplit : {x | N*t≤|F x|}={x | N*t≤F x}∪{x | N*t≤-F x} := by
    ext x
    change N*t≤|F x| ↔ N*t≤F x ∨ N*t≤-F x
    exact le_abs
  rw [hSplit,two_mul]
  apply (measure_union_le _ _).trans
  apply add_le_add
  · exact measure_weighted_centeredGammaOne_ge_le a ha ht
  · have H := measure_weighted_centeredGammaOne_ge_le (fun i ↦ -a i)
      (fun i ↦ by simpa only [abs_neg] using ha i) ht
    simpa only [F,neg_mul,Finset.sum_neg_distrib] using H

end NHBandPoisson
