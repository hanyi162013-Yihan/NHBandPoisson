module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Completing the square proves the Gaussian convolution identity at
every point, including the point where a bridge closes. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 1100000 in
private theorem ginibreGaussianPDF_product (s t : ℝ≥0) (hs : 0<s) (ht : 0<t) (x y : ℝ) :
    let u := s*t/(s+t)
    let m := (s:ℝ)*x/((s:ℝ)+(t:ℝ))
    gaussianPDF 0 s y*gaussianPDF 0 t (x-y) =
      gaussianPDF 0 (s+t) x*gaussianPDF m u y := by
  intro u m
  have hs₀ : 0<(s:ℝ) := by exact_mod_cast hs
  have ht₀ : 0<(t:ℝ) := by exact_mod_cast ht
  have hst : 0<(s:ℝ)+(t:ℝ) := add_pos hs₀ ht₀
  have hu : 0<(u:ℝ) := by
    simp only [u,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
    positivity
  have hU : ((s:ℝ)+(t:ℝ))*(u:ℝ)=(s:ℝ)*(t:ℝ) := by
    simp only [u,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
    field_simp
  have hExponent : -y^2/(2*(s:ℝ))-(x-y)^2/(2*(t:ℝ)) =
      -x^2/(2*((s:ℝ)+(t:ℝ)))-(y-m)^2/(2*(u:ℝ)) := by
    simp only [m,u,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
    field_simp [hs₀.ne',ht₀.ne',hst.ne']
    ring
  have hGaussian : -(y^2)/(2*(s:ℝ)) + (-((x-y)^2))/(2*(t:ℝ)) =
      -(x^2)/(2*((s:ℝ)+(t:ℝ)))+(-((y-m)^2))/(2*(u:ℝ)) := by
    simpa only [neg_div,sub_eq_add_neg] using hExponent
  let K (v : ℝ) := Real.sqrt (2*Real.pi*v)
  have hK : K (s:ℝ)*K (t:ℝ)=K ((s:ℝ)+(t:ℝ))*K (u:ℝ) := by
    unfold K
    rw [← Real.sqrt_mul (by positivity : 0≤2*Real.pi*(s:ℝ)),
      ← Real.sqrt_mul (by positivity : 0≤2*Real.pi*((s:ℝ)+(t:ℝ)))]
    congr 1
    calc
      _ = (2*Real.pi)^2*((s:ℝ)*(t:ℝ)) := by ring
      _ = _ := by rw [← hU]; ring
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def,sub_zero,NNReal.coe_add]
  change ((K (s:ℝ))⁻¹*Real.exp (-(y^2)/(2*(s:ℝ))))*
      ((K (t:ℝ))⁻¹*Real.exp (-((x-y)^2)/(2*(t:ℝ)))) =
    ((K ((s:ℝ)+(t:ℝ)))⁻¹*Real.exp (-(x^2)/(2*((s:ℝ)+(t:ℝ)))))*
      ((K (u:ℝ))⁻¹*Real.exp (-((y-m)^2)/(2*(u:ℝ))))
  calc
    _ = (K (s:ℝ)*K (t:ℝ))⁻¹*
        Real.exp (-(y^2)/(2*(s:ℝ))+(-((x-y)^2))/(2*(t:ℝ))) := by
      rw [Real.exp_add,mul_inv_rev]
      ring
    _ = _ := by
      rw [hK,hGaussian,Real.exp_add,mul_inv_rev]
      ring

theorem lintegral_ginibreGaussianPDF_convolution (s t : ℝ≥0) (hs : 0<s) (ht : 0<t) (x : ℝ) :
    (∫⁻ y : ℝ, gaussianPDF 0 s y*gaussianPDF 0 t (x-y))=gaussianPDF 0 (s+t) x := by
  let u := s*t/(s+t)
  let m := (s:ℝ)*x/((s:ℝ)+(t:ℝ))
  have hu : u≠0 := (div_pos (mul_pos hs ht) (add_pos hs ht)).ne'
  simp_rw [ginibreGaussianPDF_product s t hs ht x]
  change (∫⁻ y : ℝ, gaussianPDF 0 (s+t) x*gaussianPDF m u y)=_
  rw [lintegral_const_mul _ (measurable_gaussianPDF m u),lintegral_gaussianPDF_eq_one m hu,mul_one]

end NHBandPoisson
