module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The nonzero angle lifts of the Gaussian are exponentially small
on a complex disk. Bounding them there controls the Cauchy factors. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def ginibreComplexHeatLift (z : ℂ) (n : ℤ) : ℂ :=
  z-((2*Real.pi*(n:ℝ):ℝ):ℂ)

def ginibreComplexHeatGaussian (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-w^2/((2*t:ℝ):ℂ))

theorem norm_ginibreComplexHeatGaussian (t : ℝ) (w : ℂ) :
    ‖ginibreComplexHeatGaussian t w‖ = Real.exp (-(w.re^2-w.im^2)/(2*t)) := by
  rw [ginibreComplexHeatGaussian,Complex.norm_exp]
  congr 1
  rw [Complex.div_ofReal_re,Complex.neg_re,pow_two,Complex.mul_re]
  ring

theorem norm_ginibreComplexHeatGaussian_zeroLift_le (t R : ℝ) (ht : 0<t)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖ginibreComplexHeatGaussian t (ginibreComplexHeatLift z 0)‖ ≤ Real.exp (R^2/(2*t)) := by
  have h : ginibreComplexHeatLift z 0 = z := by simp [ginibreComplexHeatLift]
  rw [h,norm_ginibreComplexHeatGaussian]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi := pow_le_pow_left₀ (abs_nonneg z.im) ((Complex.abs_im_le_norm z).trans hz) 2
  rw [sq_abs] at hi
  nlinarith [sq_nonneg z.re]

theorem norm_ginibreComplexHeatGaussian_ne_zeroLift_le
    (t : ℝ) (ht : 0<t) (ht1 : t≤1) (z : ℂ) (hz : ‖z‖≤1) (n : ℤ) (hn : n≠0) :
    ‖ginibreComplexHeatGaussian t (ginibreComplexHeatLift z n)‖ ≤
      Real.exp (-2/t)*Real.exp (-2*(n:ℝ)^2) := by
  let w := ginibreComplexHeatLift z n
  have hRe : w.re = z.re - 2*Real.pi*(n:ℝ) := by simp [w,ginibreComplexHeatLift]
  have hIm : w.im=z.im := by simp [w,ginibreComplexHeatLift]
  have hInt : 1≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hi₁ : |z.im|≤1 := (Complex.abs_im_le_norm z).trans hz
  have hr₁ : |z.re|≤1 := (Complex.abs_re_le_norm z).trans hz
  have hLower : 5*|(n:ℝ)| ≤ |w.re| := by
    rw [hRe]
    have h := abs_sub (2*Real.pi*(n:ℝ)) z.re
    have h' := abs_sub_abs_le_abs_sub (2*Real.pi*(n:ℝ)) z.re
    rw [abs_sub_comm,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)] at h'
    nlinarith [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three]) (abs_nonneg (n:ℝ))]
  have hSq := pow_le_pow_left₀ (show 0≤5*|(n:ℝ)| by positivity) hLower 2
  rw [mul_pow,sq_abs,sq_abs] at hSq
  have hImSq := pow_le_pow_left₀ (abs_nonneg z.im) hi₁ 2
  rw [sq_abs,one_pow,← hIm] at hImSq
  have hnSq : 1≤(n:ℝ)^2 := (one_le_sq_iff_one_le_abs _).mpr hInt
  have hGap : 8*(n:ℝ)^2 ≤ w.re^2-w.im^2 := by nlinarith
  rw [norm_ginibreComplexHeatGaussian,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht2 : 0<2*t := by positivity
  apply (div_le_iff₀ ht2).mpr
  have he : ((-2:ℝ)/t + -2*(n:ℝ)^2) * (2*t) = -4-4*t*(n:ℝ)^2 := by
    field_simp
    ring
  rw [he]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (n:ℝ))]

end NHBandPoisson
