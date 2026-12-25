module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-! The Fourier moments of a standard real Gaussian are Hermite
polynomials times the scalar Gaussian Fourier transform. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Filter Set
open scoped NNReal ENNReal Topology

namespace NHBandPoisson

local notation "γ" => (gaussianReal 0 1)

def ginibreGaussianPhase (a x : ℝ) : ℂ :=
  Complex.exp (Complex.I*(a:ℂ)*(x:ℂ))

theorem continuous_ginibreGaussianPhase (a : ℝ) : Continuous (ginibreGaussianPhase a) := by
  unfold ginibreGaussianPhase
  fun_prop

@[simp] theorem norm_ginibreGaussianPhase (a x : ℝ) :
    ‖ginibreGaussianPhase a x‖=1 := by
  unfold ginibreGaussianPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

def ginibreGaussianFourierMoment (m : ℕ) (a : ℝ) : ℂ :=
  ∫ x : ℝ, (x:ℂ)^m*ginibreGaussianPhase a x ∂γ

theorem integrable_ginibreGaussianFourierMoment (m : ℕ) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (x:ℂ)^m*ginibreGaussianPhase a x) γ := by
  have hX : Integrable (fun x : ℝ ↦ ‖x‖^m) γ :=
    (memLp_id_gaussianReal (μ:=0) (v:=1) m).integrable_norm_pow'
  have hf : Continuous (fun x : ℝ ↦ (x:ℂ)^m*ginibreGaussianPhase a x) :=
    (Complex.continuous_ofReal.pow m).mul (continuous_ginibreGaussianPhase a)
  refine hX.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  simp only [norm_mul,norm_pow,Complex.norm_real,norm_ginibreGaussianPhase,mul_one,le_refl]

theorem hasDerivAt_ginibreGaussianFourierMoment (m : ℕ) (a : ℝ) :
    HasDerivAt (ginibreGaussianFourierMoment m) (Complex.I*ginibreGaussianFourierMoment (m+1) a) a := by
  let F (b x : ℝ) := (x:ℂ)^m*ginibreGaussianPhase b x
  let D (b x : ℝ) := Complex.I*F b x*(x:ℂ)
  have hF (b : ℝ) : Continuous (F b) :=
    (Complex.continuous_ofReal.pow m).mul (continuous_ginibreGaussianPhase b)
  have hD (b : ℝ) : Continuous (D b) :=
    (continuous_const.mul (hF b)).mul Complex.continuous_ofReal
  have hNorm (b x : ℝ) : ‖D b x‖ ≤ ‖x‖^(m+1) := by
    simp only [D,F,norm_mul,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
      norm_ginibreGaussianPhase,mul_one,pow_succ,le_refl]
  have hDeriv (b x : ℝ) : HasDerivAt (fun y ↦ F y x) (D b x) b := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x:=b)).const_mul Complex.I).mul_const (x:ℂ)).cexp
    have h' := h.const_mul ((x:ℂ)^m)
    convert h' using 1
    · rfl
    · unfold D F ginibreGaussianPhase
      simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one]
      ring
  have hInt : Integrable (fun x : ℝ ↦ ‖x‖^(m+1)) γ :=
    (memLp_id_gaussianReal (μ:=0) (v:=1) (m+1:ℕ)).integrable_norm_pow'
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := γ) (s := univ) (F := F) (F' := D) univ_mem
    (Eventually.of_forall fun b ↦ (hF b).aestronglyMeasurable)
    (integrable_ginibreGaussianFourierMoment m a) (hD a).aestronglyMeasurable
    (Eventually.of_forall fun x b _ ↦ hNorm b x) hInt
    (Eventually.of_forall fun x b _ ↦ hDeriv b x)).2
  have hEq (x : ℝ) : D a x = Complex.I*((x:ℂ)^(m+1)*ginibreGaussianPhase a x) := by
    unfold D F
    rw [pow_succ]
    ring
  simp_rw [hEq,integral_const_mul] at h
  exact h

theorem ginibreGaussianFourierMoment_zero (a : ℝ) :
    ginibreGaussianFourierMoment 0 a = (Real.exp (-a^2/2):ℂ) := by
  unfold ginibreGaussianFourierMoment
  simp only [pow_zero,one_mul]
  have h : (∫ x : ℝ, ginibreGaussianPhase a x ∂γ) = charFun γ a := by
    unfold charFun
    apply integral_congr_ae
    filter_upwards with x
    have hI : inner ℝ x a = a*x := rfl
    rw [hI,ginibreGaussianPhase,Complex.ofReal_mul]
    ring
  rw [h,charFun_gaussianReal,Complex.ofReal_exp]
  simp [neg_div]

theorem ginibreGaussianFourierMoment_eq_hermite (m : ℕ) (a : ℝ) :
    ginibreGaussianFourierMoment m a =
      Complex.I^m*((aeval a (hermite m):ℝ):ℂ)*(Real.exp (-a^2/2):ℂ) := by
  induction m generalizing a with
  | zero => simpa only [pow_zero,one_mul,hermite_zero,C_1,map_one,Complex.ofReal_one] using
      ginibreGaussianFourierMoment_zero a
  | succ m ih =>
    let G (b : ℝ) := Real.exp (-b^2/2)
    let H (b : ℝ) := (aeval b (hermite m):ℝ)
    have hG : HasDerivAt G (-a*G a) a := by
      have h := (((hasDerivAt_pow 2 a).neg).div_const 2).exp
      convert h using 1
      unfold G
      norm_num
      ring
    have hH : HasDerivAt H (aeval a ((hermite m).derivative)) a :=
      (hermite m).hasDerivAt_aeval a
    have hh := hH.ofReal_comp
    have hg := hG.ofReal_comp
    have hd := (hh.const_mul (Complex.I^m)).mul hg
    have hEq : ginibreGaussianFourierMoment m = fun b ↦ Complex.I^m*(H b:ℂ)*(G b:ℂ) :=
      funext ih
    have h := (hasDerivAt_ginibreGaussianFourierMoment m a)
    rw [hEq] at h
    have hD : Complex.I*ginibreGaussianFourierMoment (m+1) a =
        -Complex.I^m*((aeval a (hermite (m+1)):ℝ):ℂ)*(G a:ℂ) := by
      rw [h.unique hd,hermite_succ,map_sub,map_mul,aeval_X]
      simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
      unfold H
      ring
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hD,pow_succ]
    calc
      _ = (Complex.I*Complex.I)*(Complex.I^m*((aeval a (hermite (m+1)):ℝ):ℂ)*(G a:ℂ)) := by
        rw [Complex.I_mul_I]
        ring
      _ = _ := by dsimp only [G]; ring

end NHBandPoisson
