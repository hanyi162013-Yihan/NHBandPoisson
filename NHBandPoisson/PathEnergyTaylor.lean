module

public import NHBandPoisson.PathEnergyTaylorBounds

/-! The quadratic interior expansion used in the final translation step. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def pathInteriorDirectionalDerivative (q u v : ℝ) : ℝ :=
  (Real.exp v-Real.exp (-u))*pathDirectionalKernel q (Real.exp (-u)+Real.exp v-2)

theorem pathInteriorDirectionalDerivative_eq (q u v : ℝ) :
    pathInteriorDirectionalDerivative q u v =
      ratioEnergySlope q (neighborhoodRatio u v)*(Real.exp v-Real.exp (-u)) := by
  unfold pathInteriorDirectionalDerivative pathDirectionalKernel
  rw [show 3+(Real.exp (-u)+Real.exp v-2)=neighborhoodRatio u v by unfold neighborhoodRatio; ring]
  unfold ratioEnergySlope
  field_simp [(neighborhoodRatio_pos u v).ne']

theorem hasDerivAt_pathInteriorDirectional (q u v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ localEnergy q (u+t) (v+t)) (pathInteriorDirectionalDerivative q u v) 0 := by
  rw [pathInteriorDirectionalDerivative_eq]
  simpa [neighborhoodSlope,sub_eq_add_neg, add_comm] using hasDerivAt_localEnergy q u v 1 1 0

/-- The quadratic term is a difference of squares, so it telescopes
when summed over overlapping interior neighborhoods. -/
theorem pathInteriorDirectionalDerivative_quadratic (q u v : ℝ) (hq : 0 ≤ q) (hq' : q≤1)
    (h : |u|+|v|≤1) :
    |pathInteriorDirectionalDerivative q u v - ((1-q)/3*(u+v)+(1+q)/18*(v^2-u^2))| ≤
      100*(|u|+|v|)^3 := by
  let r := |u|+|v|
  let w := Real.exp (-u)+Real.exp v-2
  let H := Real.exp v-Real.exp (-u)
  let c := pathDirectionalKernelConstant q
  let d := pathDirectionalKernelLinear q
  let K := pathDirectionalKernel q w
  let A := u+v
  let B := (v^2-u^2)/2
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : |-u|≤1 := by rw [abs_neg]; linarith only [h,abs_nonneg v]
  have hv : |v|≤1 := by linarith only [h,abs_nonneg u]
  have h2sum : u^2+v^2≤r^2 := by
    unfold r
    rw [← sq_abs u,← sq_abs v]
    nlinarith only [mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have h3sum : |u|^3+|v|^3≤r^3 := by
    unfold r
    nlinarith only [mul_nonneg (sq_nonneg |u|) (abs_nonneg v),mul_nonneg (abs_nonneg u) (sq_nonneg |v|)]
  have hU := Real.abs_exp_sub_one_le hu
  have hV := Real.abs_exp_sub_one_le hv
  rw [abs_neg] at hU
  have hw : |w|≤2*r := by
    unfold w r
    have hh := abs_add_le (Real.exp (-u)-1) (Real.exp v-1)
    rw [show Real.exp (-u)-1+(Real.exp v-1)=Real.exp (-u)+Real.exp v-2 by ring] at hh
    linarith only [hU,hV,hh]
  have hH : |H|≤2*r := by
    unfold H r
    have hh := abs_sub_le (Real.exp v-1) 0 (Real.exp (-u)-1)
    rw [sub_zero,zero_sub,abs_neg,
      show Real.exp v-1-(Real.exp (-u)-1)=Real.exp v-Real.exp (-u) by ring] at hh
    linarith only [hU,hV,hh]
  have hU2 := Real.abs_exp_sub_one_sub_id_le hu
  have hV2 := Real.abs_exp_sub_one_sub_id_le hv
  rw [neg_sq] at hU2
  have hw2 : |w-(v-u)|≤r^2 := by
    unfold w
    have hh := abs_add_le (Real.exp (-u)-1-(-u)) (Real.exp v-1-v)
    rw [show Real.exp (-u)-1-(-u)+(Real.exp v-1-v)=Real.exp (-u)+Real.exp v-2-(v-u) by ring] at hh
    linarith only [hU2,hV2,h2sum,hh]
  have hH2 : |H-A|≤r^2 := by
    unfold H A
    have hh := abs_sub_le (Real.exp v-1-v) 0 (Real.exp (-u)-1-(-u))
    rw [sub_zero,zero_sub,abs_neg,
      show Real.exp v-1-v-(Real.exp (-u)-1-(-u))=Real.exp v-Real.exp (-u)-(u+v) by ring] at hh
    linarith only [hU2,hV2,h2sum,hh]
  have hU3 := abs_exp_sub_quadratic_le_cubic (-u) hu
  have hV3 := abs_exp_sub_quadratic_le_cubic v hv
  rw [abs_neg,neg_sq] at hU3
  have hH3 : |H-A-B|≤r^3 := by
    unfold H A B
    have hh := abs_sub_le (Real.exp v-1-v-v^2/2) 0 (Real.exp (-u)-1-(-u)-u^2/2)
    rw [sub_zero,zero_sub,abs_neg,
      show Real.exp v-1-v-v^2/2-(Real.exp (-u)-1-(-u)-u^2/2)=
        Real.exp v-Real.exp (-u)-(u+v)-(v^2-u^2)/2 by ring] at hh
    linarith only [hU3,hV3,h3sum,hh]
  have hD : 1 ≤ 3+w := by unfold w; linarith only [Real.exp_pos (-u),Real.exp_pos v]
  have hcd : |c|≤1 ∧ |d|≤1 := pathDirectionalKernel_coeff_bounds q hq hq'
  have hK0 : |K-c-d*w|≤9*w^2 := pathDirectionalKernel_remainder_le q w hq hq' (by linarith only [hw,h]) hD
  have hwsq : w^2≤(2*r)^2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have hK : |K-c-d*(v-u)|≤37*r^2 := by
    rw [show K-c-d*(v-u) = (K-c-d*w)+d*(w-(v-u)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have hd : |d| * |w-(v-u)| ≤ 1*r^2 := mul_le_mul hcd.2 hw2 (abs_nonneg _) (by norm_num)
    nlinarith only [hK0,hwsq,hd]
  have hvu : |v-u|≤r := by unfold r; simpa [abs_neg,add_comm,sub_eq_add_neg] using abs_add_le v (-u)
  have hFormula : pathInteriorDirectionalDerivative q u v - ((1-q)/3*(u+v)+(1+q)/18*(v^2-u^2)) =
      c*(H-A-B)+d*(v-u)*(H-A)+H*(K-c-d*(v-u)) := by
    unfold pathInteriorDirectionalDerivative H A B K c d pathDirectionalKernelConstant pathDirectionalKernelLinear
    ring
  rw [hFormula]
  refine (abs_add_le ..).trans ?_
  have hcTerm : |c*(H-A-B)|≤r^3 := by
    rw [abs_mul]
    exact (mul_le_mul hcd.1 hH3 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hdTerm : |d*(v-u)*(H-A)|≤r^3 := by
    rw [abs_mul,abs_mul]
    have h1 : |d| * |v-u|≤r := (mul_le_mul hcd.2 hvu (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    exact (mul_le_mul h1 hH2 (abs_nonneg _) hr).trans_eq (by ring)
  have hHterm : |H*(K-c-d*(v-u))|≤74*r^3 := by
    rw [abs_mul]
    exact (mul_le_mul hH hK (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h12 : |c*(H-A-B)+d*(v-u)*(H-A)| ≤ 2*r^3 := by
    exact (abs_add_le ..).trans ((add_le_add hcTerm hdTerm).trans_eq (by ring))
  nlinarith only [h12,hHterm,pow_nonneg hr 3]

end NHBandPoisson
