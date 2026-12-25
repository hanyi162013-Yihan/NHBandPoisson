module

public import NHBandPoisson.CrossoverScalarAngularProduct
public import NHBandPoisson.CrossoverScalarLocalRemainders
public import NHBandPoisson.CrossoverRankOneRadialGamma

/-! The lower-order logarithm in (16.2) is bounded by the local
quadratic energy on the regular angular chart. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem neg_log_norm_crossoverRankOneAngularFactor_le {p x : ℝ} (h : |p|+|x|≤1) :
    -Real.log ‖crossoverRankOneAngularFactor p x‖≤(2/3)*(p^2+x^2) := by
  let t := ‖crossoverRankOneAngularFactor p x‖
  have hT : ‖crossoverRankOneAngularFactor p x-1‖≤1/3 :=
    (norm_crossoverRankOneAngularFactor_sub_one_le p x).trans
      (div_le_div_of_nonneg_right h (by norm_num))
  have ht : 1/2≤t := by
    have h' := norm_add_le (crossoverRankOneAngularFactor p x) (1-crossoverRankOneAngularFactor p x)
    rw [add_sub_cancel,norm_one,norm_sub_rev] at h'
    change 1≤t+_ at h'
    linarith only [hT,h']
  have ht₀ : 0<t := (by norm_num : (0:ℝ)<1/2).trans_le ht
  have hSq : 1-t^2≤(p^2+x^2)/3 := by
    rw [show t^2=(3+2*(Real.cos p+Real.cos x+Real.cos (p+x)))/9 from
      crossoverRankOneAngularFactor_normSq p x]
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := p),Real.one_sub_sq_div_two_le_cos (x := x),
      Real.one_sub_sq_div_two_le_cos (x := p+x),sq_nonneg (p-x)]
  change -Real.log t ≤ _
  by_cases ht₁ : t≤1
  · rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr ht₀)).trans ?_
    have hInv : t⁻¹-1=(1-t)/t := by field_simp
    rw [hInv]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr ht₁) (by norm_num : (0:ℝ)<1/2) ht).trans ?_
    have hLt : t^2≤t := by simpa only [pow_two] using mul_le_of_le_one_right ht₀.le ht₁
    linarith only [hLt,hSq]
  · exact (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge ht₁))).trans (by positivity)

theorem norm_exp_crossoverRankOneAngularLogWeight_le {p x q W : ℝ} (h : |p|+|x|≤1) :
    let T := crossoverRankOneAngularFactor p x
    ‖Complex.exp (crossoverRankOneAngularLogWeight W q T)‖ ≤
      Real.exp (W*(Complex.log T+(q:ℂ)*(T⁻¹-1)).re+(2/3)*(p^2+x^2)) := by
  intro T
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [crossoverRankOneAngularLogWeight,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re]
  linarith only [neg_log_norm_crossoverRankOneAngularFactor_le h]

theorem norm_crossoverRankOneRadialCommonFactor (n : ℕ) (q : ℝ) :
    ‖crossoverRankOneRadialCommonFactor n q‖ = crossoverRadialGammaConstant n (n+1:ℝ) q := by
  unfold crossoverRankOneRadialCommonFactor crossoverRadialGammaConstant
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤(n+1:ℝ) by positivity),Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,inv_pow]

end NHBandPoisson
