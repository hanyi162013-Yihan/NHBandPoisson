module

public import NHBandPoisson.RealShapeGammaMoments
public import NHBandPoisson.CenteredExponentialFifthMoment
public import NHBandPoisson.AbsoluteExponentialMoments
public import NHBandPoisson.DiagonalDensity

/-! Bounded deterministic coefficients in an independent centered
exponential sum give every fixed moment at its square-root scale. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_exp_centeredGammaOne_le {t : ℝ} (ht : |t|≤1/2) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (t*(x-1))) ∂gammaMeasure 1 1)≤ENNReal.ofReal (Real.exp (2*t^2)) := by
  have ht₁ : 0<1-t := by have := (le_abs_self t).trans ht; linarith
  have hμ : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t*x))) :=
    ((measurable_id.const_mul t).exp).ennreal_ofReal
  have he (x : ℝ) : ENNReal.ofReal (Real.exp (t*(x-1)))=
      ENNReal.ofReal (Real.exp (-t))*ENNReal.ofReal (Real.exp (t*x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [lintegral_const_mul _ hμ]
  have h := lintegral_exp_neg_mul_realShapeGamma (a:=1) (r:=1) (u:=-t) zero_lt_one zero_lt_one
    (by simpa only [sub_eq_add_neg] using ht₁)
  simp only [neg_neg,Real.rpow_one,one_div,← sub_eq_add_neg] at h
  rw [h,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_log ht₁,← Real.exp_neg,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := (neg_le_abs (Real.log (1-t)+t)).trans (abs_log_one_sub_add_le_two_sq ht)
  linarith only [H]

set_option maxHeartbeats 5600000 in
theorem lintegral_exp_weighted_centeredGammaOne_le {I : Type*} [Fintype I]
    (a : I→ℝ) (ha : ∀ i,|a i|≤1/2) :
    (∫⁻ x : I→ℝ,ENNReal.ofReal (Real.exp (∑ i,a i*(x i-1)))
      ∂Measure.pi (fun _ : I ↦ gammaMeasure 1 1))≤
      ENNReal.ofReal (Real.exp (2*∑ i,(a i)^2)) := by
  let μ := gammaMeasure 1 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let g (i : I) (x : ℝ) := ENNReal.ofReal (Real.exp (a i*(x-1)))
  have hg (i : I) : Measurable (g i) := ((measurable_id.sub_const _).const_mul _).exp.ennreal_ofReal
  have he (x : I→ℝ) : ENNReal.ofReal (Real.exp (∑ i,a i*(x i-1)))=∏ i,g i (x i) := by
    rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _)]
  simp_rw [he]
  let _ : MeasureSpace ℝ := ⟨μ⟩
  have hProd : (∫⁻ x : I→ℝ,∏ i,g i (x i) ∂Measure.pi (fun _ : I ↦ μ))=
      ∏ i,∫⁻ x,g i x ∂μ := lintegral_pi_prod g hg
  rw [hProd]
  calc
    _ ≤ ∏ i,ENNReal.ofReal (Real.exp (2*(a i)^2)) :=
      Finset.prod_le_prod fun i _ ↦ lintegral_exp_centeredGammaOne_le (ha i)
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _),← Real.exp_sum,Finset.mul_sum]

set_option maxHeartbeats 6500000 in
theorem lintegral_abs_pow_weighted_centeredGammaOne_le {I : Type*} [Fintype I] [Nonempty I]
    (a : I→ℝ) (ha : ∀ i,|a i|≤1) (m : ℕ) :
    let N := (Fintype.card I:ℝ)
    let s := 2*Real.sqrt N
    (∫⁻ x : I→ℝ,ENNReal.ofReal (|(∑ i,a i*(x i-1))/s|^m)
      ∂Measure.pi (fun _ : I ↦ gammaMeasure 1 1))≤
      (m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))) := by
  intro N s
  let μ := Measure.pi (fun _ : I ↦ gammaMeasure 1 1)
  let f (x : I→ℝ) := (∑ i,a i*(x i-1))/s
  have hN : 1≤N := by unfold N; exact_mod_cast Fintype.card_pos
  have hNpos : 0<N := zero_lt_one.trans_le hN
  have hS : 2≤s := by
    unfold s
    have h := Real.sqrt_le_sqrt hN
    rw [Real.sqrt_one] at h
    linarith only [h]
  have hs : 0<s := (by norm_num : (0:ℝ)<2).trans_le hS
  have hf : Measurable f :=
    (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).sub_const _).const_mul _).div_const _
  have H (b : I→ℝ) (hb : ∀ i,|b i|≤1) :
      (∫⁻ x : I→ℝ,ENNReal.ofReal (Real.exp ((∑ i,b i*(x i-1))/s)) ∂μ)≤
        ENNReal.ofReal (Real.exp (1/2)) := by
    have hSmall (i : I) : |b i/s|≤1/2 := by
      rw [abs_div,abs_of_pos hs]
      exact (div_le_div_of_nonneg_right (hb i) hs.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hS)
    have hSum (x : I→ℝ) : (∑ i,b i*(x i-1))/s=∑ i,(b i/s)*(x i-1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hSum]
    refine (lintegral_exp_weighted_centeredGammaOne_le (fun i ↦ b i/s) hSmall).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hPow (i : I) : (b i/s)^2≤s⁻¹^2 := by
      rw [div_pow,inv_pow,← one_div]
      have hb' : (b i)^2≤(1:ℝ) := by simpa only [one_pow,abs_one] using
        (sq_le_sq.mpr ((hb i).trans_eq abs_one.symm))
      exact div_le_div_of_nonneg_right hb' (sq_nonneg _)
    calc
      _ ≤ 2*∑ _ : I,s⁻¹^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hPow i) (by norm_num)
      _ = 1/2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_pow,show s^2=4*N by
          unfold s; norm_num [mul_pow,Real.sq_sqrt hNpos.le]]
        change 2*(N*(4*N)⁻¹)=1/2
        field_simp
        norm_num
  have hP : (∫⁻ x,ENNReal.ofReal (Real.exp (f x)) ∂μ)≤ENNReal.ofReal (Real.exp (1/2)) := H a ha
  have hM : (∫⁻ x,ENNReal.ofReal (Real.exp (-f x)) ∂μ)≤ENNReal.ofReal (Real.exp (1/2)) := by
    have h := H (fun i ↦ -a i) (fun i ↦ by simpa only [abs_neg] using ha i)
    simpa only [f,neg_mul,Finset.sum_neg_distrib,neg_div] using h
  have hExp := lintegral_exp_abs_le_signed_sum μ hf 1
  simp only [one_mul,neg_one_mul] at hExp
  exact (lintegral_pow_le_factorial_mul_lintegral_exp μ (continuous_abs.measurable.comp hf)
    (fun _ ↦ abs_nonneg _) m).trans
    (mul_le_mul' le_rfl ((hExp.trans (add_le_add hP hM)).trans_eq (two_mul _).symm))

end NHBandPoisson
