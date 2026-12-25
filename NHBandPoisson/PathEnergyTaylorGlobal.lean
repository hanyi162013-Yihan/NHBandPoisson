module

public import NHBandPoisson.PathEnergyTaylor
public import NHBandPoisson.PathGibbsFiniteness

/-! The quadratic expansion has a controlled cubic remainder over any
bounded increment profile, including the boundary layer. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_ratioEnergySlope_le_four {q R : ℝ} (hq : 0 ≤ q) (hq' : q≤1) (hR : 1≤R) :
    |ratioEnergySlope q R| ≤ 4 := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hA : 1/R≤1 := div_le_one_of_le₀ hR hRp.le
  have hB : 3*q/R^2≤3 := by
    apply (div_le_iff₀ (by positivity : 0 < R^2)).mpr
    linarith only [hq',hR2]
  unfold ratioEnergySlope
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0≤1/R),abs_of_nonneg (by positivity : 0≤3*q/R^2)]
  linarith only [hA,hB]

theorem abs_pathInteriorDirectionalDerivative_le {q x y D : ℝ} (hq : 0 ≤ q) (hq' : q≤1)
    (hx : |x|≤D) (hy : |y|≤D) :
    |pathInteriorDirectionalDerivative q x y| ≤ 8*Real.exp D := by
  have hR : 1≤neighborhoodRatio x y := by
    unfold neighborhoodRatio
    have h₁ := Real.exp_pos (-x)
    have h₂ := Real.exp_pos y
    linarith only [h₁,h₂]
  have hE : |Real.exp y-Real.exp (-x)|≤2*Real.exp D := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.exp_pos y).le,abs_of_nonneg (Real.exp_pos (-x)).le]
    linarith only [Real.exp_le_exp.mpr ((le_abs_self y).trans hy),
      Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)]
  rw [pathInteriorDirectionalDerivative_eq,abs_mul]
  have h := mul_le_mul (abs_ratioEnergySlope_le_four hq hq' hR) hE (abs_nonneg _) (by norm_num : (0 : ℝ)≤4)
  linarith only [h]

noncomputable def pathTaylorConstant (D : ℝ) : ℝ := 102+8*Real.exp D

theorem pathTaylorConstant_nonneg (D : ℝ) : 0 ≤ pathTaylorConstant D := by
  unfold pathTaylorConstant
  positivity

theorem pathInteriorDirectionalDerivative_quadratic_on_cube (q x y D : ℝ)
    (hq : 0 ≤ q) (hq' : q≤1) (hx : |x|≤D) (hy : |y|≤D) :
    |pathInteriorDirectionalDerivative q x y - ((1-q)/3*(x+y)+(1+q)/18*(y^2-x^2))| ≤
      pathTaylorConstant D*(|x|+|y|)^3 := by
  let r := |x|+|y|
  have hr : 0≤r := by unfold r; positivity
  by_cases h : r≤1
  · exact (pathInteriorDirectionalDerivative_quadratic q x y hq hq' h).trans
      (mul_le_mul_of_nonneg_right (by unfold pathTaylorConstant; linarith only [Real.exp_pos D]) (by positivity))
  have h1 : 1≤r := le_of_lt (lt_of_not_ge h)
  have h13 : (1 : ℝ)≤r^3 := one_le_pow₀ h1
  have hr13 : r≤r^3 := by simpa using (pow_le_pow_right₀ h1 (by norm_num : (1 : ℕ)≤3))
  have hr23 : r^2≤r^3 := pow_le_pow_right₀ h1 (by norm_num)
  have hLin : |(1-q)/3*(x+y)|≤r := by
    rw [abs_mul,abs_of_nonneg (by linarith only [hq'] : (0 : ℝ)≤(1-q)/3)]
    have hM := mul_le_mul (show (1-q)/3≤1 by linarith only [hq]) (abs_add_le x y) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul,r] using hM
  have hSq : |y^2-x^2|≤r^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg y),abs_of_nonneg (sq_nonneg x),← sq_abs y,← sq_abs x]
    unfold r
    nlinarith only [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hQuad : |(1+q)/18*(y^2-x^2)|≤r^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤(1+q)/18)]
    simpa only [one_mul] using mul_le_mul (show (1+q)/18≤1 by linarith only [hq'])
      hSq (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
  refine (abs_sub _ _).trans ?_
  have h0 := abs_pathInteriorDirectionalDerivative_le hq hq' hx hy
  have hSum := abs_add_le ((1-q)/3*(x+y)) ((1+q)/18*(y^2-x^2))
  have hExp : 8*Real.exp D≤8*Real.exp D*r^3 := by
    exact le_mul_of_one_le_right (by positivity) h13
  change _ ≤ pathTaylorConstant D*r^3
  unfold pathTaylorConstant
  linarith only [h0,hSum,hLin,hQuad,hExp,hr13,hr23,pow_nonneg hr 3]

end NHBandPoisson
