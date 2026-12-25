module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! Symmetrization bounds the centered exponential moment of any
bounded Lipschitz readout of a real standard Gaussian. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

theorem integrable_of_measurable_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=M)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)⟩

theorem integrable_exp_of_measurable_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ Real.exp (f x)) μ :=
  integrable_of_measurable_abs_le hf.exp
    fun x ↦ (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x)))

private theorem integral_of_symmetrized_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : X × X → ℝ} (hF : Integrable F (μ.prod μ)) :
    (∫ p, (F p+F p.swap)/2 ∂μ.prod μ) = ∫ p, F p ∂μ.prod μ := by
  have hFs : Integrable (fun p : X × X ↦ F p.swap) (μ.prod μ) := hF.swap
  rw [integral_div,integral_add hF hFs,integral_prod_swap]
  ring

set_option maxHeartbeats 6200000 in
theorem integral_exp_centered_gaussian_lipschitz_le {f : ℝ → ℝ} (hf : Measurable f)
    {M K : ℝ} (hM : ∀ x, |f x| ≤ M) (hK : 0 ≤ K)
    (hLip : ∀ x y, |f x-f y| ≤ K*|x-y|) (t : ℝ) :
    let μ := gaussianReal 0 1
    (∫ x, Real.exp (t*(f x-∫ y, f y ∂μ)) ∂μ) ≤ Real.exp (t^2*K^2) := by
  intro μ
  let m := ∫ y, f y ∂μ
  let F (p : ℝ × ℝ) := Real.exp (t*(f p.1-f p.2))
  let G (p : ℝ × ℝ) := Real.exp ((t*K)*(p.1-p.2))
  have hfm : Integrable f μ := integrable_of_measurable_abs_le hf hM
  have hDiff (x y : ℝ) : |t*(f x-f y)| ≤ |t| * (2*M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hM x,hM y])) (abs_nonneg _)
  have hFi : Integrable F (μ.prod μ) :=
    integrable_exp_of_measurable_abs_le (((hf.comp measurable_fst).sub
      (hf.comp measurable_snd)).const_mul t) (fun p ↦ hDiff p.1 p.2)
  have hJ (x : ℝ) : Real.exp (t*(f x-m)) ≤ ∫ y, F (x,y) ∂μ := by
    let D (y : ℝ) := t*(f x-f y)
    have hD : Measurable D := (measurable_const.sub hf).const_mul t
    have hDi : Integrable D μ := integrable_of_measurable_abs_le hD (hDiff x)
    have hExp : Integrable (fun y ↦ Real.exp (D y)) μ := integrable_exp_of_measurable_abs_le hD (hDiff x)
    have hA : (∫ y, D y ∂μ) = t*(f x-m) := by
      unfold D m
      rw [integral_const_mul,integral_sub (integrable_const _) hfm,integral_const]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hDi hExp
    rwa [hA] at h
  have hXi : Integrable (fun x ↦ Real.exp (t*(f x-m))) μ :=
    integrable_exp_of_measurable_abs_le ((hf.sub_const m).const_mul t) fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hM x) le_rfl)) (abs_nonneg _)
  have hSplit (p : ℝ × ℝ) :
      G p = Real.exp ((t*K)*p.1)*Real.exp ((-(t*K))*p.2) := by
    unfold G
    rw [← Real.exp_add]
    congr 1
    ring
  have hGi : Integrable G (μ.prod μ) := by
    rw [show G = (fun p : ℝ × ℝ ↦ Real.exp ((t*K)*p.1)*Real.exp ((-(t*K))*p.2)) from
      funext hSplit]
    exact (integrable_exp_mul_gaussianReal (t*K)).mul_prod (integrable_exp_mul_gaussianReal (-(t*K)))
  have hPoint (p : ℝ × ℝ) : (F p+F p.swap)/2 ≤ (G p+G p.swap)/2 := by
    have he (x y : ℝ) (a : ℝ) : a*(y-x) = -(a*(x-y)) := by ring
    change (Real.exp (t*(f p.1-f p.2))+Real.exp (t*(f p.2-f p.1)))/2 ≤
      (Real.exp ((t*K)*(p.1-p.2))+Real.exp ((t*K)*(p.2-p.1)))/2
    rw [he (f p.1) (f p.2),he p.1 p.2,← Real.cosh_eq,← Real.cosh_eq,Real.cosh_le_cosh]
    rw [abs_mul t,abs_mul (t*K),abs_mul t K,abs_of_nonneg hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip _ _) (abs_nonneg _)
  have hG : (∫ p, G p ∂μ.prod μ) = Real.exp (t^2*K^2) := by
    simp_rw [hSplit]
    rw [integral_prod_mul (fun x : ℝ ↦ Real.exp ((t*K)*x)) (fun y : ℝ ↦ Real.exp ((-(t*K))*y))]
    change mgf id μ (t*K)*mgf id μ (-(t*K)) = _
    simp only [μ,mgf_id_gaussianReal,NNReal.coe_one,one_mul,neg_sq]
    rw [← Real.exp_add]
    congr 1
    ring
  change (∫ x, Real.exp (t*(f x-m)) ∂μ) ≤ _
  calc
    _ ≤ ∫ x, ∫ y, F (x,y) ∂μ ∂μ :=
      integral_mono hXi hFi.integral_prod_left hJ
    _ = ∫ p, F p ∂μ.prod μ := (integral_prod F hFi).symm
    _ = ∫ p, (F p+F p.swap)/2 ∂μ.prod μ := (integral_of_symmetrized_eq hFi).symm
    _ ≤ ∫ p, (G p+G p.swap)/2 ∂μ.prod μ :=
      integral_mono ((hFi.add hFi.swap).div_const _) ((hGi.add hGi.swap).div_const _) hPoint
    _ = _ := (integral_of_symmetrized_eq hGi).trans hG

end NHBandPoisson
