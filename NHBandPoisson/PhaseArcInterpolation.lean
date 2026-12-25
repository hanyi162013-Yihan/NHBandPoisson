module

public import NHBandPoisson.VectorPolynomialIntervalInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Interpolation on a real interval or a short arc, as in (E.2). -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def phaseAtAngle (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem continuous_phaseAtAngle : Continuous phaseAtAngle :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

@[simp] theorem norm_phaseAtAngle (x : ℝ) : ‖phaseAtAngle x‖=1 := by
  simp [phaseAtAngle,Complex.norm_exp]

theorem phaseAtAngle_re (x : ℝ) : (phaseAtAngle x).re=Real.cos x := by
  rw [phaseAtAngle,mul_comm,Complex.exp_ofReal_mul_I]
  simp [← Complex.ofReal_cos]

theorem norm_phaseAtAngle_sub (x y : ℝ) :
    ‖phaseAtAngle x-phaseAtAngle y‖=2*|Real.sin ((x-y)/2)| := by
  have hMul : phaseAtAngle (x-y)*phaseAtAngle y=phaseAtAngle x := by
    simp only [phaseAtAngle,← Complex.exp_add,← mul_add,Complex.ofReal_sub,sub_add_cancel]
  have he : phaseAtAngle x-phaseAtAngle y=(phaseAtAngle (x-y)-1)*phaseAtAngle y := by
    rw [sub_mul,hMul,one_mul]
  rw [he,norm_mul,norm_phaseAtAngle,mul_one,phaseAtAngle,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

theorem abs_sub_le_norm_phaseAtAngle_sub (x y : ℝ) (h : |x-y|≤Real.pi) :
    (2/Real.pi)*|x-y|≤‖phaseAtAngle x-phaseAtAngle y‖ := by
  have hy : |(x-y)/2|≤Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hS := Real.mul_abs_le_abs_sin hy
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hS
  rw [norm_phaseAtAngle_sub]
  linarith

theorem norm_vectorPolynomialEval_le_integral_phaseArc {D : ℕ} (a : Fin (D+1) → E)
    {u v : ℝ} (huv : u<v) (hLen : v-u≤1) (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval a z‖≤
      ((8*((D:ℝ)+1)/(2/Real.pi))^D * (2*((D:ℝ)+1)^2))/(v-u)^(D+1) *
        ∫ x in Icc u v, ‖vectorPolynomialEval a (phaseAtAngle x)‖ := by
  apply norm_vectorPolynomialEval_le_integral_parametric a phaseAtAngle continuous_phaseAtAngle huv
    (by positivity) (fun x _ ↦ by simp) _ z hz
  intro x hx y hy
  apply abs_sub_le_norm_phaseAtAngle_sub
  apply abs_le.mpr
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,Real.two_le_pi]

theorem norm_vectorPolynomialEval_le_integral_realInterval {D : ℕ} (a : Fin (D+1) → E)
    {u v : ℝ} (huv : u<v) (hlo : -2≤u) (hhi : v≤2) (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval a z‖≤
      ((8*((D:ℝ)+1))^D * (2*((D:ℝ)+1)^2))/(v-u)^(D+1) *
        ∫ x in Icc u v, ‖vectorPolynomialEval a (x : ℂ)‖ := by
  have h := norm_vectorPolynomialEval_le_integral_parametric a (fun x ↦ (x : ℂ))
    Complex.continuous_ofReal huv (show (0:ℝ)<1 by norm_num)
    (fun x hx ↦ by simpa using abs_le.mpr ⟨hlo.trans hx.1,hx.2.trans hhi⟩)
    (fun x _ y _ ↦ by simp [← Complex.ofReal_sub]) z hz
  simpa only [div_one] using h

end NHBandPoisson
