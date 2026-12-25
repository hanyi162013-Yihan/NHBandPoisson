module

public import NHBandPoisson.GinibreGaussianFourierMoments
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Fourier.FourierTransform

/-! A translated and scaled Gaussian moment has an exact Fourier
transform expressed by the normalized Gaussian moments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped FourierTransform

namespace NHBandPoisson

def ginibreShiftedGaussianFourierInput (m : ℕ) (t a b x : ℝ) : ℂ :=
  ((x-a:ℝ):ℂ)^m * ginibreGaussianPhase b x * (Real.exp (-t*(x-a)^2/2):ℂ)

theorem continuous_ginibreShiftedGaussianFourierInput (m : ℕ) (t a b : ℝ) :
    Continuous (ginibreShiftedGaussianFourierInput m t a b) := by
  unfold ginibreShiftedGaussianFourierInput
  have hP : Continuous (fun x : ℝ ↦ ((x-a:ℝ):ℂ)^m) := by fun_prop
  have hG : Continuous (fun x : ℝ ↦ (Real.exp (-t*(x-a)^2/2):ℂ)) := by fun_prop
  exact (hP.mul (continuous_ginibreGaussianPhase b)).mul hG

private theorem integral_ginibreStandardGaussianMoment (m : ℕ) (b : ℝ) :
    (∫ x : ℝ, (x:ℂ)^m * ginibreGaussianPhase b x * (Real.exp (-x^2/2):ℂ)) =
      (Real.sqrt (2*Real.pi):ℂ)*ginibreGaussianFourierMoment m b := by
  let C : ℝ := Real.sqrt (2*Real.pi)
  have hC : (C:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show 0<2*Real.pi by positivity)).ne'
  unfold ginibreGaussianFourierMoment
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv]
  change _ = (C:ℂ)*((C:ℂ)⁻¹*(Real.exp (-(x^2)/2):ℂ)*_)
  field_simp

theorem integral_ginibreShiftedGaussianFourierInput
    (m : ℕ) (t a b : ℝ) (ht : 0<t) :
    (∫ x : ℝ, ginibreShiftedGaussianFourierInput m t a b x) =
      ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) *
        (((Real.sqrt t)⁻¹:ℝ):ℂ)^m *
        ginibreGaussianPhase b a * ginibreGaussianFourierMoment m (b/Real.sqrt t) := by
  let r := Real.sqrt t
  let G (y : ℝ) : ℂ := (y:ℂ)^m * ginibreGaussianPhase (b/r) y * (Real.exp (-y^2/2):ℂ)
  let P : ℂ := ((r⁻¹:ℝ):ℂ)^m * ginibreGaussianPhase b a
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hrr : r^2=t := Real.sq_sqrt ht.le
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hpoint (x : ℝ) : ginibreShiftedGaussianFourierInput m t a b x =
      P * G (r*(x-a)) := by
    have hp : ((((x-a):ℝ):ℂ)^m) = ((r⁻¹:ℝ):ℂ)^m * ((r*(x-a):ℝ):ℂ)^m := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp
    have hPhase : ginibreGaussianPhase b x =
        ginibreGaussianPhase b a * ginibreGaussianPhase (b/r) (r*(x-a)) := by
      unfold ginibreGaussianPhase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have he : -t*(x-a)^2/2=-(r*(x-a))^2/2 := by
      rw [mul_pow,hrr]
      ring
    rw [ginibreShiftedGaussianFourierInput,hp,hPhase,he]
    unfold P G
    ac_rfl
  simp_rw [hpoint,integral_const_mul]
  let Gs (x : ℝ) := G (r*x)
  change P*(∫ x : ℝ, Gs (x + -a)) = _
  rw [integral_add_right_eq_self Gs (-a)]
  change P*(∫ x : ℝ, G (r*x)) = _
  rw [Measure.integral_comp_mul_left G r, abs_of_nonneg (inv_nonneg.mpr hr.le),
    Complex.real_smul, integral_ginibreStandardGaussianMoment]
  change _ = ((Real.sqrt (2*Real.pi)/r:ℝ):ℂ) * ((r⁻¹:ℝ):ℂ)^m *
    ginibreGaussianPhase b a * ginibreGaussianFourierMoment m (b/r)
  dsimp only [P]
  rw [Complex.ofReal_div]
  simp only [div_eq_mul_inv,Complex.ofReal_inv]
  ac_rfl

theorem fourier_ginibreShiftedGaussianFourierInput
    (m : ℕ) (t a b ξ : ℝ) (ht : 0<t) :
    (𝓕 (ginibreShiftedGaussianFourierInput m t a b)) ξ =
      ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) *
        (((Real.sqrt t)⁻¹:ℝ):ℂ)^m *
        ginibreGaussianPhase (b-2*Real.pi*ξ) a *
          ginibreGaussianFourierMoment m ((b-2*Real.pi*ξ)/Real.sqrt t) := by
  rw [fourier_real_eq_integral_exp_smul,
    ← integral_ginibreShiftedGaussianFourierInput m t a (b-2*Real.pi*ξ) ht]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,ginibreShiftedGaussianFourierInput]
  have hPhase : Complex.exp ((-2*Real.pi*x*ξ:ℝ)*Complex.I) * ginibreGaussianPhase b x =
      ginibreGaussianPhase (b-2*Real.pi*ξ) x := by
    unfold ginibreGaussianPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hPhase]
  ac_rfl

end NHBandPoisson
