module

public import NHBandPoisson.RealDensityDerivativeLaplace

/-! A Laplace factorization identifies the signed density difference
and each of its derivatives by uniqueness of the Laplace transform. -/

public noncomputable section

open Filter MeasureTheory

namespace NHBandPoisson.RealDensityDerivativeChain

set_option maxHeartbeats 3300000 in
theorem value_sub_eq_mul_value_of_laplace_factorization {P Q R : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {m n l : ℕ} (DP : RealDensityDerivativeChain P m) (DQ : RealDensityDerivativeChain Q n)
    (DR : RealDensityDerivativeChain R l)
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x) (hR : ∀ᵐ x ∂R, 0 ≤ x)
    {j k : ℕ} (hJ : j ≤ m) (hJ' : j ≤ n) (hK : j+k ≤ l) {b : ℝ}
    (hL : ∀ u > (0:ℝ), (∫ x, Real.exp (-u*x) ∂P)-(∫ x, Real.exp (-u*x) ∂Q) =
      b*u^k*(∫ x, Real.exp (-u*x) ∂R)) (t : ℝ) :
    DP.value j t-DQ.value j t = b*DR.value (j+k) t := by
  let f := DP.value j
  let g := DQ.value j
  let h := DR.value (j+k)
  let F (x : ℝ) := f x-g x
  let G (x : ℝ) := b*h x
  let U (x : ℝ) := F x-G x
  have hf := DP.bounds j hJ
  have hg := DQ.bounds j hJ'
  have hh := DR.bounds (j+k) hK
  have hF : Continuous F := hf.continuous.sub hg.continuous
  have hG : Continuous G := hh.continuous.const_mul b
  have hf₀ (x : ℝ) (hx : x < 0) : f x = 0 := DP.value_eq_zero_of_nonpos hP hJ hx.le
  have hg₀ (x : ℝ) (hx : x < 0) : g x = 0 := DQ.value_eq_zero_of_nonpos hQ hJ' hx.le
  have hh₀ (x : ℝ) (hx : x < 0) : h x = 0 := DR.value_eq_zero_of_nonpos hR hK hx.le
  have hF₀ (x : ℝ) (hx : x < 0) : F x = 0 := by unfold F; rw [hf₀ x hx,hg₀ x hx,sub_self]
  have hG₀ (x : ℝ) (hx : x < 0) : G x = 0 := by unfold G; rw [hh₀ x hx,mul_zero]
  have hU₀ (x : ℝ) (hx : x < 0) : U x = 0 := by unfold U; rw [hF₀ x hx,hG₀ x hx,sub_zero]
  have hFI : Integrable F := hf.translation.integrable.sub hg.translation.integrable
  have hGI : Integrable G := hh.translation.integrable.const_mul b
  have hU : U = 0 := by
    refine eq_zero_of_continuous_integrable_laplace_eq_zero (hFI.sub hGI) (hF.sub hG) hU₀ ?_
    intro u hu
    have hI := integrable_exp_neg_mul_of_integrable_nonnegative_support hFI hF.measurable hF₀ hu.le
    have hGI' := integrable_exp_neg_mul_of_integrable_nonnegative_support hGI hG.measurable hG₀ hu.le
    have hIf : Integrable (fun x ↦ Real.exp (-u*x)*f x) := integrable_exp_neg_mul_of_integrable_nonnegative_support hf.translation.integrable hf.continuous.measurable
      hf₀ hu.le
    have hIg : Integrable (fun x ↦ Real.exp (-u*x)*g x) := integrable_exp_neg_mul_of_integrable_nonnegative_support hg.translation.integrable hg.continuous.measurable
      hg₀ hu.le
    have hF' : (∫ x, Real.exp (-u*x)*F x) =
        u^j*((∫ x, Real.exp (-u*x) ∂P)-(∫ x, Real.exp (-u*x) ∂Q)) := by
      change (∫ x, Real.exp (-u*x)*(f x-g x)) = _
      simp_rw [mul_sub]
      rw [integral_sub hIf hIg]
      change (∫ x, Real.exp (-u*x)*DP.value j x)-(∫ x, Real.exp (-u*x)*DQ.value j x) = _
      rw [DP.integral_exp_neg_mul_value hP hJ hu,DQ.integral_exp_neg_mul_value hQ hJ' hu]
    have hG' : (∫ x, Real.exp (-u*x)*G x) = b*u^(j+k)*(∫ x, Real.exp (-u*x) ∂R) := by
      simp_rw [G,mul_left_comm _ b,integral_const_mul]
      change b*(∫ x, Real.exp (-u*x)*DR.value (j+k) x) = _
      rw [DR.integral_exp_neg_mul_value hR hK hu,mul_assoc]
    have he : (∫ x, Real.exp (-u*x)*U x) =
        (∫ x, Real.exp (-u*x)*F x)-(∫ x, Real.exp (-u*x)*G x) := by
      change (∫ x, Real.exp (-u*x)*(F x-G x)) = _
      simp_rw [mul_sub]
      exact integral_sub hI hGI'
    rw [he,hF',hG',hL u hu,pow_add]
    ring
  have hT := congrFun hU t
  change DP.value j t-DQ.value j t-b*DR.value (j+k) t = 0 at hT
  exact sub_eq_zero.mp hT

end NHBandPoisson.RealDensityDerivativeChain
